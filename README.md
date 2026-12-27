# The Cube Locally Maximizes the Isotropic Constant among Origin-Symmetric Convex Bodies

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/BCZCM.CQVCS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25695233  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25671061

## Abstract

The sharp slicing conjecture states that no origin-symmetric convex body has a larger isotropic constant than the cube, that is, L_K ≤ 1/√12. We prove that in every dimension n ≥ 2 the cube is a strict local maximizer, up to invertible linear maps: every such body K ⊂ ℝ^n at Banach–Mazur distance at most 1 + 10^(−6)/n from the cube satisfies this bound, with equality exactly when K is a parallelepiped. No assumption on the faces of K is needed. The entropy form of the conjecture states that the gap G(X) = 2h(X) − n log 12 − log det Cov(X) is never negative for random vectors X in ℝ^n with an even log-concave density, where h is the differential entropy. For the uniform law on K the gap is −2n log(√12 L_K). We prove G(X) ≥ 0 whenever two superlevel sets of the density are close enough, in an explicit sense, to one common cube. In each fixed dimension this covers all even log-concave laws with densities in a weak neighborhood of the uniform law on any centered parallelepiped. In both results the gap is at least an absolute positive constant times the total variation distance d from the law to the uniform laws on centered parallelepipeds. Conversely, G(X) ≤ 12nd for every even log-concave law with a density and d ≤ 1/(6n). Cutting off the corners of the cube shows that the first power of d is optimal in both bounds and a factor of order n is necessary in the second. For even log-concave densities with identity covariance and 0 < d < 1/(64n²), the squared quadratic Wasserstein distance to the nearest rotated cube with identity covariance is at most C d^(1 + 2/n) if n ≥ 3 and C d² log(e + 1/d) if n = 2, with an absolute constant C. In a smaller total variation neighborhood the same bounds hold with G(X) in place of d. These rates are sharp in each fixed dimension. Both conjectures remain open in general.

## Contents

- `paper/cube_local_maximizer_isotropic_constant_v2.pdf`: the paper (v2, 17 pages).
- `paper/cube_local_maximizer_isotropic_constant_v2.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization (`lean/README.md`, `lean/WHAT_TO_READ.md`, `lean/CLAIM_MAP.tsv`, `lean/RegistryChallenge.lean`, `lean/RegistrySolution.lean`, `lean/comparator.json`, `lean/licenses/`).
- `LICENSE`, `NOTICE`: repository license and third-party notices.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## Lean 4 Formalization

Lean 4 and nanoda checked the proofs, and `lake comparator` checked that the six proved theorems match their stated declarations. The [Lean 4 formalization](lean/README.md) covers all six main results of version 1 (Theorems 1.1, 1.2, 1.3, and 9.1, Corollary 1.4, and Proposition 1.5, including the equality and sharpness assertions), using only Lean's three standard axioms with no external mathematical results assumed. The global symmetric slicing and entropy conjectures remain open.

- Lean 4 source: https://github.com/david44hello/paper_cube_local_maximizer_isotropic_constant/tree/main/lean
- Proof guide & claim map: [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv)

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Third-party files listed by path and upstream revision in `NOTICE` retain their original Apache-2.0 licenses (see `NOTICE` and `lean/licenses/`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_cube_local_maximizer_isotropic_constant/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_cube_local_maximizer_isotropic_constant/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (238 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 18:29:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981876** (`2026-12-27 18:51:23 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_cube_local_maximizer_isotropic_constant/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_cube_local_maximizer_isotropic_constant/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:55:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981758** (`2026-12-27 00:08:52 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_cube_local_maximizer_isotropic_constant/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_cube_local_maximizer_isotropic_constant/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 19:00:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981880** (`2026-12-27 19:25:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
