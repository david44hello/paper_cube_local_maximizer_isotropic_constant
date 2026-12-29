# The Sharp Slicing Conjecture for Symmetric Convex Bodies Holds Near the Cube in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/BCZCM.CQVCS  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25748298  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25671061  
**Hexagon Math:** https://hexagonmath.org/2612.09853

## Abstract

The sharp slicing conjecture for symmetric bodies states that the cube has the largest isotropic constant among all origin-symmetric convex bodies in ℝ^n. We prove that in every dimension n ≥ 2 the cube is a strict local maximizer, up to invertible linear maps, among all such bodies within Banach–Mazur distance 1 + 10^(−6)/n of it. The entropy form of the conjecture states that among all even log-concave densities with a given covariance matrix the uniform density on a centered parallelepiped has the smallest entropy. In each fixed dimension n ≥ 2 we prove this for all such densities close enough to one of these uniform densities. In both cases the entropy (for a body, that of its uniform density) exceeds the conjectured minimum by at least an absolute positive constant times the total variation distance to the set of uniform densities on centered parallelepipeds, and this linear rate is optimal. For such densities with identity covariance we also bound the quadratic transport distance to the nearest rotated cube, at a rate that is sharp in each fixed dimension. Both conjectures remain open in general.

## Lean 4 Verification

Lean 4 and nanoda checked the proofs, and `lake comparator` checked that the six proved theorems match their stated declarations. The [Lean 4 formalization](lean/README.md) covers all six main results (Theorems 1.1, 1.2, 1.3, and 9.1, Corollary 1.4, and Proposition 1.5, including the equality and sharpness assertions), using only Lean's three standard axioms with no external mathematical results assumed. The global symmetric slicing and entropy conjectures remain open.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_cube_local_maximizer_isotropic_constant/

## Contents

- `paper/cube_local_maximizer_isotropic_constant_v3.pdf`: the paper (v3, 24 pages).
- `paper/cube_local_maximizer_isotropic_constant_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_cube_local_maximizer_isotropic_constant/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_cube_local_maximizer_isotropic_constant/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 10:51:01 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982155** (`2026-12-29 11:04:30 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
