/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-- Unicode alias used throughout this zero-Mathlib package (Lean core no longer
binds `ℕ` by default; Mathlib normally supplies it). -/
notation "ℕ" => Nat

/-- Fully reducible integer square root (kernel-`decide`-friendly).
Lean 4.34's `Nat.sqrt` evaluates at runtime but does not reduce under `decide`. -/
def natSqrt : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let rec go : Nat → Nat
      | 0 => 0
      | c + 1 =>
        if (c + 1) * (c + 1) ≤ n + 2 then c + 1 else go c
    go (n + 2)

namespace EcdlpCurve

open LawfulBEq

-- ============================================================================
-- 1. Core Arithmetic, Curve Law & BSGS Subroutines
-- ============================================================================

/-- Modular exponentiation (structural recursion so `decide`/`#print axioms` stay kernel-clean).
Equivalent to binary exponentiation on these toy fields; linear in `exp` is fine for `p ≤ 11`. -/
def modPow (base exp m : ℕ) : ℕ :=
  match exp with
  | 0 => 1 % m
  | e + 1 => (modPow base e m * (base % m)) % m

def modInv (a p : ℕ) : ℕ :=
  modPow (a % p) (p - 2) p

def modSub (a b p : ℕ) : ℕ :=
  (a % p + p - (b % p)) % p

inductive ECPoint where
  | inf : ECPoint
  | aff (x y : ℕ) : ECPoint
  deriving Repr, DecidableEq

/-- Affines on `y² = x³ - x² - 12`, i.e. `(y*y + x*x + 12) % p == (x*x*x) % p`. -/
def onCurve (p : ℕ) : ECPoint → Bool
  | .inf => true
  | .aff x y =>
    x < p && y < p &&
    ((y * y + x * x + 12) % p == (x * x * x) % p)

def ecNeg (p : ℕ) : ECPoint → ECPoint
  | .inf => .inf
  | .aff x y => .aff (x % p) ((p - (y % p)) % p)

def ecAdd (p : ℕ) (P Q : ECPoint) : ECPoint :=
  match P, Q with
  | .inf, R => R
  | R, .inf => R
  | .aff x1 y1, .aff x2 y2 =>
    if x1 % p == x2 % p then
      if (y1 + y2) % p == 0 then .inf
      else
        let num := modSub (3 * x1 * x1) (2 * x1) p
        let den := (2 * y1) % p
        let lam := (num * modInv den p) % p
        let x3 := modSub (lam * lam + 1) (x1 + x2) p
        let y3 := modSub (lam * modSub x1 x3 p) y1 p
        .aff x3 y3
    else
      let num := modSub y2 y1 p
      let den := modSub x2 x1 p
      let lam := (num * modInv den p) % p
      let x3 := modSub (lam * lam + 1) (x1 + x2) p
      let y3 := modSub (lam * modSub x1 x3 p) y1 p
      .aff x3 y3

def ecSub (p : ℕ) (P Q : ECPoint) : ECPoint :=
  ecAdd p P (ecNeg p Q)

/-- Scalar multiplication by repeated addition (structural in `k` for kernel `decide`). -/
def ecMul (p : ℕ) (k : ℕ) (P : ECPoint) : ECPoint :=
  match k with
  | 0 => .inf
  | k' + 1 => ecAdd p (ecMul p k' P) P

def IsECDLPWitness (p : ℕ) (G Q : ECPoint) (k : ℕ) : Prop :=
  onCurve p G = true ∧ onCurve p Q = true ∧ ecMul p k G = Q

def babyTable (p m : ℕ) (G : ECPoint) : List (ℕ × ECPoint) :=
  let rec go (rem idx : ℕ) (cur : ECPoint) (acc : List (ℕ × ECPoint)) : List (ℕ × ECPoint) :=
    match rem with
    | 0 => acc.reverse
    | rem' + 1 => go rem' (idx + 1) (ecAdd p cur G) ((idx, cur) :: acc)
  go m 0 .inf []

def bsgsSearch (p m steps : ℕ) (G Q : ECPoint) : Option ℕ :=
  let table := babyTable p m G
  let giantStep := ecMul p m G
  let rec go (rem i : ℕ) (curTarget : ECPoint) : Option ℕ :=
    match rem with
    | 0 => none
    | rem' + 1 =>
      match table.find? (fun entry => entry.2 == curTarget) with
      | some (j, _) =>
        let k := i * m + j
        if ecMul p k G == Q then some k
        else go rem' (i + 1) (ecSub p curTarget giantStep)
      | none =>
        go rem' (i + 1) (ecSub p curTarget giantStep)
  go steps 0 Q

def bsgsSolve (p orderBound : ℕ) (G Q : ECPoint) : Option ℕ :=
  let m := natSqrt orderBound + 1
  bsgsSearch p m m G Q

-- ============================================================================
-- 2. Chinese Remainder Theorem (CRT) & Two-Factor Pohlig–Hellman Solver
-- ============================================================================

/-- Bounded modular inverse search `u ∈ {0, ..., m - 1}` such that `(a * u) % m = 1 % m`. -/
def findModInv (a m : ℕ) : Option ℕ :=
  (List.range m).find? fun u => (a * u) % m == 1 % m

/-- Recombine `k ≡ k1 (mod m1)` and `k ≡ k2 (mod m2)` via Garner's formula.
Uses `(k2 % m2) % m1` in the correction term so `crt2_sound` holds for arbitrary `k2`. -/
def crt2 (k1 m1 k2 m2 : ℕ) : Option ℕ :=
  if m1 = 0 ∨ m2 = 0 then none
  else
    match findModInv (m2 % m1) m1 with
    | none => none
    | some inv2 =>
      let k2r := k2 % m2
      let diff := (k1 % m1 + m1 - (k2r % m1)) % m1
      let t := (diff * inv2) % m1
      some (k2r + m2 * t)

theorem findModInv_spec (a m u : ℕ) (h : findModInv a m = some u) :
    (a * u) % m = 1 % m := by
  unfold findModInv at h
  have := List.find?_some h
  simpa [beq_iff_eq] using this

private theorem mod_mul_mod_right (a b m : ℕ) : (a * (b % m)) % m = (a * b) % m := by
  calc
    (a * (b % m)) % m = ((a % m) * (b % m)) % m := by rw [Nat.mul_mod a, Nat.mod_mod]
    _ = (a * b) % m := by rw [← Nat.mul_mod]

private theorem mul_mod_mul_mod_left (a b m : ℕ) : ((a % m) * b) % m = (a * b) % m := by
  calc
    ((a % m) * b) % m = ((a % m) * (b % m)) % m := by rw [Nat.mul_mod (a % m), Nat.mod_mod]
    _ = (a * b) % m := by rw [← Nat.mul_mod]

private theorem mul_mod_assoc_inv (a d i m : ℕ) :
    (a * ((d * i) % m)) % m = (((a * i) % m) * d) % m := by
  calc
    (a * ((d * i) % m)) % m
        = (a * (d * i)) % m := by rw [mod_mul_mod_right]
    _   = (a * (i * d)) % m := by rw [Nat.mul_comm d i]
    _   = ((a * i) * d) % m := by rw [Nat.mul_assoc]
    _   = (((a * i) % m) * d) % m := by rw [← mul_mod_mul_mod_left]

private theorem add_mod_mod (a b m : ℕ) : (a + b % m) % m = (a + b) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem one_mul_mod_of_lt (diff m : ℕ) (hm : 0 < m) (hd : diff < m) :
    ((1 % m) * diff) % m = diff := by
  if h1 : m = 1 then
    have : diff = 0 := by omega
    simp [h1, this]
  else
    have : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.one_mul, Nat.mod_eq_of_lt hd]

/-- CRT correctness: whenever `crt2 k1 m1 k2 m2 = some k`,
    `k % m1 = k1 % m1` and `k % m2 = k2 % m2`. -/
theorem crt2_sound (k1 m1 k2 m2 k : ℕ) (hcrt : crt2 k1 m1 k2 m2 = some k) :
    k % m1 = k1 % m1 ∧ k % m2 = k2 % m2 := by
  unfold crt2 at hcrt
  split at hcrt
  · contradiction
  · next hne =>
    have hm1 : 0 < m1 := by
      cases Nat.eq_zero_or_pos m1 with
      | inl h => exact False.elim (hne (Or.inl h))
      | inr h => exact h
    have hm2 : 0 < m2 := by
      cases Nat.eq_zero_or_pos m2 with
      | inl h => exact False.elim (hne (Or.inr h))
      | inr h => exact h
    cases hfind : findModInv (m2 % m1) m1 with
    | none =>
      rw [hfind] at hcrt; contradiction
    | some inv2 =>
      rw [hfind] at hcrt
      injection hcrt with hk
      subst hk
      have hinv := findModInv_spec (m2 % m1) m1 inv2 hfind
      constructor
      · have hdiff_lt :
            (k1 % m1 + m1 - (k2 % m2) % m1) % m1 < m1 := Nat.mod_lt _ hm1
        have hA :
            (k2 % m2
                + m2 * ((((k1 % m1 + m1 - (k2 % m2) % m1) % m1) * inv2) % m1)) % m1
              = ((k2 % m2) % m1
                  + ((m2 % m1)
                      * ((((k1 % m1 + m1 - (k2 % m2) % m1) % m1) * inv2) % m1))
                      % m1) % m1 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        have hB :
            ((m2 % m1)
                * ((((k1 % m1 + m1 - (k2 % m2) % m1) % m1) * inv2) % m1)) % m1
              = ((((m2 % m1) * inv2) % m1)
                  * ((k1 % m1 + m1 - (k2 % m2) % m1) % m1)) % m1 :=
          mul_mod_assoc_inv _ _ _ _
        have hC :
            ((((m2 % m1) * inv2) % m1)
                * ((k1 % m1 + m1 - (k2 % m2) % m1) % m1)) % m1
              = ((1 % m1) * ((k1 % m1 + m1 - (k2 % m2) % m1) % m1)) % m1 := by
          rw [hinv]
        have hD :
            ((1 % m1) * ((k1 % m1 + m1 - (k2 % m2) % m1) % m1)) % m1
              = (k1 % m1 + m1 - (k2 % m2) % m1) % m1 :=
          one_mul_mod_of_lt _ _ hm1 hdiff_lt
        have hE :
            (k2 % m2
                + m2 * ((((k1 % m1 + m1 - (k2 % m2) % m1) % m1) * inv2) % m1)) % m1
              = ((k2 % m2) % m1 + ((k1 % m1 + m1 - (k2 % m2) % m1) % m1)) % m1 := by
          rw [hA, hB, hC, hD]
        rw [hE]
        have hF :
            ((k2 % m2) % m1 + ((k1 % m1 + m1 - (k2 % m2) % m1) % m1)) % m1
              = ((k2 % m2) % m1 + (k1 % m1 + m1 - (k2 % m2) % m1)) % m1 :=
          add_mod_mod _ _ _
        have hG :
            (k2 % m2) % m1 + (k1 % m1 + m1 - (k2 % m2) % m1) = k1 % m1 + m1 := by
          have : (k2 % m2) % m1 ≤ k1 % m1 + m1 := by
            have : (k2 % m2) % m1 < m1 := Nat.mod_lt _ hm1
            omega
          omega
        rw [hF, hG, Nat.add_mod_right, Nat.mod_mod]
      · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- Full composite-order Pohlig–Hellman solver for `#E(F_p) = m1 * m2`. -/
def pohligHellman2 (p m1 m2 : ℕ) (G Q : ECPoint) : Option ℕ :=
  match bsgsSolve p m1 (ecMul p m2 G) (ecMul p m2 Q),
        bsgsSolve p m2 (ecMul p m1 G) (ecMul p m1 Q) with
  | some k1, some k2 =>
    match crt2 k1 m1 k2 m2 with
    | some k => if _h : ecMul p k G = Q then some k else none
    | none => none
  | _, _ => none

/-- Master soundness: a successful `pohligHellman2` run yields an ECDLP witness. -/
theorem pohligHellman2_sound (p m1 m2 : ℕ) (G Q : ECPoint) (k : ℕ)
    (hG : onCurve p G = true)
    (hQ : onCurve p Q = true)
    (hsolve : pohligHellman2 p m1 m2 G Q = some k) :
    IsECDLPWitness p G Q k := by
  refine ⟨hG, hQ, ?_⟩
  simp only [pohligHellman2] at hsolve
  split at hsolve
  · next k1 k2 heq =>
    split at hsolve
    · next k' hcrt =>
      split at hsolve
      · next hchk =>
        injection hsolve with hk
        subst hk
        exact hchk
      · contradiction
    · contradiction
  · contradiction

-- ============================================================================
-- 3. Kernel-Checked Composite-Order Solutions on E(F_7) & E(F_11) (#E = 10 = 2 * 5)
-- ============================================================================

def G : ECPoint := .aff 4 6

-- Test 1: Solve [k](4, 6) = (0, 3) on E(F_7), #E = 10 = 2*5, expects k = 6.
#eval pohligHellman2 7 2 5 G (.aff 0 3)

theorem ph_F7_k6 : IsECDLPWitness 7 G (.aff 0 3) 6 :=
  pohligHellman2_sound 7 2 5 G (.aff 0 3) 6 (by decide) (by decide) (by decide)

/-- Test 2 helper: `Q = [9]G` on E(F_11). -/
def Q11 : ECPoint := ecMul 11 9 G

-- Test 2: Solve [k](4, 6) = [9](4, 6) on E(F_11), #E = 10 = 2*5, expects k = 9.
#eval (Q11, pohligHellman2 11 2 5 G Q11)

theorem ph_F11_k9 : IsECDLPWitness 11 G Q11 9 :=
  pohligHellman2_sound 11 2 5 G Q11 9 (by decide) (by decide) (by decide)

#print axioms crt2_sound
#print axioms pohligHellman2_sound
#print axioms ph_F7_k6
#print axioms ph_F11_k9

end EcdlpCurve
