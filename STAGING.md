# Staging notes (ecdlp-lake-template)

Staged at `/workspace/ecdlp-lake-template/` for Github Actions to create
`BenFrohman/ecdlp-lake-template` and push. This tree is **not** published to
Zenodo and the GitHub remote is **not** created from this staging step.

## Toolchain

`lean-toolchain` → `leanprover/lean4:v4.34.1`

Chosen because:

- Lean 4.26’s core has no `Nat.sqrt` (and Ben’s draft called `Nat.sqrt`).
- Lean 4.34.1 is installed on the box; we still ship a **reducible** `natSqrt`
  so `decide` works (Lean’s own `Nat.sqrt` evaluates under `#eval` but does not
  reduce under kernel `decide`).

## Build

```text
lake build   # SUCCESS — see staging log
```

Log: `/workspace/ecdlp-lake-template-staging/lake-build-structural3.log`
(re-run after warning fix may refresh this).

`#print axioms` on success:

- `crt2_sound` → `propext`, `Quot.sound`
- `pohligHellman2_sound`, `ph_F7_k6`, `ph_F11_k9` → `propext` only
- zero `sorryAx`

## Semantic / build fixes applied (necessary for a true build)

1. **`notation "ℕ" => Nat`** — Lean core no longer binds `ℕ` without Mathlib.
2. **`modPow` bugfix** — draft recursed on `e` / `e % 2` inside `e+1`; inverses
   were wrong (e.g. `modInv 5 7 = 4` instead of `3`), so `ecAdd` left the curve.
   Fixed to structural linear recursion (also kernel-`decide`-friendly).
3. **`ecMul`** — draft used binary method with `(k'+1)/2` (well-founded, not
   kernel-reducible). Replaced with structural repeated addition for toy orders.
4. **`natSqrt`** — local reducible sqrt; `bsgsSolve` uses it instead of opaque
   `Nat.sqrt`.
5. **`crt2`** — correction term uses `(k2 % m2) % m1` (Garner) so `crt2_sound`
   is actually true for unreduced `k2`. Draft mixed `k2 % m1` with `k2 % m2`.
6. **`crt2` guard** — `m1 = 0 ∨ m2 = 0` (Prop) instead of Bool `==` for `omega`.
7. **`crt2_sound` proof** — rewritten for zero-Mathlib core lemmas.
8. **`pohligHellman2`** — Prop-dite `if _h : ecMul p k G = Q` for a clean
   soundness proof; no `let`s blocking `split`.
9. **Doc comments before `#eval`** — turned into `--` comments (Lean rejects
   `/-- -/ #eval`).

Curve equation in `onCurve` kept exactly:
`(y * y + x * x + 12) % p == (x * x * x) % p` (i.e. \(y^2 = x^3 - x^2 - 12\)).

## Out of scope here

- Creating the GitHub repository / push (Github Actions agent)
- Zenodo deposit
