# ecdlp-lake-template

[![Zenodo DOI](https://img.shields.io/badge/Zenodo%20DOI-pending%20Depositor-lightgrey)](paper/ecdlp-lake-template-paper.pdf)

[![Lean 4 CI](https://github.com/BenFrohman/ecdlp-lake-template/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/BenFrohman/ecdlp-lake-template/actions/workflows/lean_action_ci.yml)

Zero-Mathlib, zero-`sorry` Lean 4 formalization of the Elliptic Curve Discrete
Logarithm Problem (ECDLP) on the curve

$$
E : y^2 = x^3 - x^2 - 12 \qquad (\Delta = -2^9 \cdot 3 \cdot 41)
$$

over tiny prime fields. This is a **toy-field** ECDLP formalization
(`#E(F_7) = #E(F_11) = 10 = 2 \cdot 5`). It does **not** claim results about
cryptographic curves (secp256k1, etc.), Clay problems, or real-world key recovery.

**Author:** Benjamin Stanley Frohman  
**ORCID:** [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)  
**License:** Apache-2.0 (code); see `LICENSE` / `NOTICE`.

Grok AI assisted with scaffolding and collaboration on this repository. Grok is
**not** a co-author.

## Verified modules

| Module | Contents |
| --- | --- |
| `EcdlpLakeTemplate.PohligHellmanCRT` | Prime-field arithmetic, curve law (`ecAdd`, `ecMul`, `onCurve`), baby-step giant-step (`bsgsSolve`), Garner CRT (`crt2`, `crt2_sound`), composite-order Pohlig–Hellman (`pohligHellman2`, `pohligHellman2_sound`), and kernel-checked witnesses `ph_F7_k6`, `ph_F11_k9`. |

Concrete kernel-checked solutions:

- \(E(\mathbb{F}_7)\): \([6](4,6) = (0,3)\)
- \(E(\mathbb{F}_{11})\): \([9](4,6) = (4,5)\)

Axiom audit (`#print axioms`): theorems depend only on standard axioms
(`propext`, and `Quot.sound` for `crt2_sound`). No `sorry`, no Mathlib, no
`native_decide`.

## Status / residual

Open for larger fields and richer subgroup towers. Residual stays open beyond
these toy orders.

## Build

Requires [elan](https://github.com/leanprover/elan). Toolchain pin is in
`lean-toolchain` (Lean 4.34.1).

```bash
lake build
```

CI: `.github/workflows/lean_action_ci.yml` runs `leanprover/lean-action@v1`, then an explicit
`lake build`, a grep audit (no Mathlib, no `sorry`/`admit`/`native_decide`, no custom `axiom`),
and an axiom audit (`scripts/check_axioms.sh`) that re-runs the `#print axioms` commands and fails
if any axiom outside `propext`, `Classical.choice`, `Quot.sound` appears, on pushes and PRs to `main`.

## Paper and Certificate

- **Full Paper (LaTeX + Lean 4):** [paper/ecdlp-lake-template-paper.pdf](paper/ecdlp-lake-template-paper.pdf)
- **Pure Lean 4 Source & CI Certificate:** [paper/ecdlp-lake-template-lean-certificate.pdf](paper/ecdlp-lake-template-lean-certificate.pdf)
- **Signed Manifest:** [paper/SHA256SUMS](paper/SHA256SUMS) and [paper/SHA256SUMS.sig](paper/SHA256SUMS.sig)
- **Zenodo Paper DOI:** Pending Zenodo Depositor publication.
- **License:** Paper CC BY 4.0 (© 2027 Benjamin Stanley Frohman); code Apache-2.0. Grok AI helped with scaffolding, not as a co-author.
