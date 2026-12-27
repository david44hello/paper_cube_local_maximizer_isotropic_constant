<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean checked the proofs of the six main results. | Passed |
| nanoda | An independent proof checker verified the exported proofs. | Passed |
| Comparator | The six theorems match their stated Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_cube_local_maximizer_isotropic_constant/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# The Cube Locally Maximizes the Isotropic Constant among Origin-Symmetric Convex Bodies

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_cube_local_maximizer_isotropic_constant).

We work in dimension n ≥ 2 with compact, origin-symmetric convex bodies of nonempty interior and nonnegative, even, upper semicontinuous, log-concave probability densities. For a body K we use its uniform law U_K. The global symmetric slicing and entropy conjectures remain open.

The gap is G = 2h − n ln 12 − ln det Cov, where h is differential entropy and ln denotes the natural logarithm. For a uniform law on K this equals −2n ln(√12 L_K), with L_K the isotropic constant. The distance d is the infimum of total variation distances to uniform laws on centered parallelepipeds. Total variation is half the integrated absolute difference of densities.

Let Q be the cube [−1, 1]ⁿ. For a density f put Kₜ = {x ∣ f(x) ≥ exp(−t) f(0)}, s = 10⁻⁷/n, η = 10⁻⁶/(32n) and r = (s/16)(η/8)ⁿ.

| Result | What the proof covers |
| --- | --- |
| Theorem 1.1 | At Banach–Mazur distance at most 1 + 10⁻⁶/n from Q, the gap is at least an absolute positive multiple of d. In this neighborhood 12ⁿ det Cov(U_K) ≤ vol(K)² and L_K ≤ 1/√12, each with equality exactly for centered parallelepipeds. |
| Theorem 1.2 | If Q/(1+η) ⊆ A Kₛ ⊆ A K₁ ⊆ Q for one invertible linear A, then G ≥ c d for an absolute c > 0, with zero gap exactly for uniform laws on centered parallelepipeds. |
| Theorem 1.3 | G ≤ (4n+4)d − log(1−3nd) for d < 1/(3n), and G ≤ 12nd for d ≤ 1/(6n). |
| Corollary 1.4 | For d < r the inclusions of Theorem 1.2 hold and c d ≤ G ≤ 12nd with the same c. In fixed dimension the same conclusions hold in a relative weak neighborhood of every uniform law on a centered parallelepiped. |
| Proposition 1.5 | In the neighborhood of Theorem 1.1 the lower bound in terms of Banach–Mazur distance minus one has optimal power n. In Corollary 1.4 both powers of d are optimal and the upper bound needs a factor of order n. |
| Theorem 9.1 | For identity covariance, the infimum of the squared quadratic transport distances to rotated cubes with identity covariance is at most C Φₙ(d) for d < 1/(64n²) and at most C Φₙ(G) for d < r. The same absolute C works in both. The orders are sharp in each fixed dimension, including the planar logarithm. |

For v > 0 the profile Φₙ(v) is v^(1+2/n) for n ≥ 3 and v² log(e+1/v) for n = 2. Its value at zero is zero.

All six results are proved without external theorem hypotheses or computer checks taken as assumptions. The proof library introduces no additional axioms. The [reading guide](WHAT_TO_READ.md) explains the definitions, proof routes and third-party sources. The [claim map](CLAIM_MAP.tsv) links each result to its Lean declaration.

## How to verify

Install Lean through elan. From this directory, with network access for the pinned dependencies, run

```sh
./scripts/check.sh
```

The script builds the solution, checks the axiom dependencies of each main declaration and runs Lean's comparator against the separate statement file. Success ends with a zero exit status. Only the independent comparison file contains six intentionally open proof bodies. The solution never imports it. The zero counts in the metadata refer to the proof library and solution.

Copyright (C) Dave Goel 2026–now. The original proof and documentation are licensed under CC-BY-NC-SA-4.0. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE) for the scope of the third-party licenses.
