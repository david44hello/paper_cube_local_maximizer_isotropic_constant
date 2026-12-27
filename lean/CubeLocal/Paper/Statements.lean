-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Paper.Body
public import CubeLocal.Proofs.Isotropic
public import CubeLocal.Paper.Transport
public import CubeLocal.Proofs.Density
public import CubeLocal.Proofs.Product.Normalize

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

private theorem density_result : ∃ c : ℝ, 0 < c ∧ DensityBound c := by
  let C : ℝ := 16 * 12375000
  have hC : 0 < C := by unfold C; norm_num
  have hfit : Fitted C := proposition_2_1
  have hw : ProductEstimate (414780 * C + 1) :=
    fun _ hn _ hf hs => Product.product_witness hC hfit hn hf hs
  exact ⟨_, inv_pos.mpr (by positivity), density_of_product (by positivity) hw⟩

/-- Theorem 1.1. For every compact origin-symmetric convex body with nonempty
interior in dimension n ≥ 2 and Banach–Mazur distance at most 1 + 10⁻⁶/n,
the lower gap coefficient is absolute. Equality in either the determinant
or isotropic-constant bound characterizes centered parallelepipeds. -/
theorem local_cube :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n → ∀ K : Set (Space n),
      Body K → bm K ≤ 1 + radius n →
        c * distCube (unif K) ≤ gap (unif K) ∧
        12 ^ n * (cov (unif K)).det ≤ vol K ^ 2 ∧
        (vol K ^ 2 = 12 ^ n * (cov (unif K)).det ↔ parallelotope K) ∧
        isotropicConstant K ≤ 1 / Real.sqrt 12 ∧
        (isotropicConstant K = 1 / Real.sqrt 12 ↔ parallelotope K) := by
  obtain ⟨c, hc, hb⟩ := theorem_1_1
  refine ⟨c, hc, fun n hn K hk hd => ?_⟩
  obtain ⟨hl, hu, he⟩ := hb n hn K hk hd
  obtain ⟨hu', he'⟩ := isotropic_iff hn hk
  exact ⟨hl, hu, he, hu'.mpr hu, he'.trans he⟩

/-- Theorem 1.2. Let f be a nonnegative, even, upper semicontinuous,
log-concave probability density in dimension n ≥ 2. With s = 10⁻⁷/n and
η = 10⁻⁶/(32n), require Q/(1+η) ⊆ A K_s ⊆ A K_1 ⊆ Q for one invertible
linear A. Under these inclusions the linear lower coefficient is absolute,
and zero gap characterizes uniform laws on centered parallelepipeds. -/
theorem local_density :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n → ∀ f : Density n, EvenLaw f → twoLevels f →
      c * distCube f ≤ gap f ∧ (gap f = 0 ↔ uniformImage f) := density_result

/-- Theorem 1.3. For a nonnegative, even, upper semicontinuous, log-concave
probability density in dimension n ≥ 2, the first upper bound requires
d < 1/(3n). The linear bound holds if d ≤ 1/(6n). -/
theorem converse :
    ∀ (n : ℕ), 2 ≤ n → ∀ f : Density n, EvenLaw f → distCube f < 1 / (3 * n : ℝ) →
      gap f ≤ (4 * n + 4) * distCube f - Real.log (1 - 3 * n * distCube f) ∧
      (distCube f ≤ 1 / (6 * n : ℝ) → gap f ≤ 12 * n * distCube f) := theorem_1_3

/-- Corollary 1.4. In dimension n ≥ 2 consider only nonnegative, even, upper
semicontinuous, log-concave probability densities. With s = 10⁻⁷/n and
η = 10⁻⁶/(32n), d < (s/16)(η/8)ⁿ implies the two-level condition and both
linear bounds. The lower constant is shared with Theorem 1.2. In fixed
dimension the same conclusions hold on a relative weak neighborhood
of the uniform law on each invertible linear image of the cube. -/
theorem near_cube :
    ∃ c : ℝ, 0 < c ∧ DensityBound c ∧ ∀ (n : ℕ), 2 ≤ n →
      (∀ f : Density n, EvenLaw f → distCube f < threshold n →
        twoLevels f ∧ c * distCube f ≤ gap f ∧ gap f ≤ 12 * n * distCube f) ∧
      ∀ A : Frame n, weakNear (unif (A '' cube n)) (nearConclusion c) := by
  obtain ⟨c, hc, hl⟩ := density_result
  exact ⟨c, hc, hl, neighborhood_of_bounds hl upper⟩

/-- Proposition 1.5. For compact origin-symmetric convex bodies with nonempty
interior in dimension n ≥ 2 and Banach–Mazur distance at most 1 + 10⁻⁶/n,
the exponent n is optimal. Both local total variation powers are optimal
and a factor of order n is necessary even for uniform laws on symmetric convex bodies. -/
theorem optimal_powers :
    (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n → ∀ K : Set (Space n),
      Body K → bm K ≤ 1 + radius n →
        c * ((bm K - 1) / 8) ^ n ≤ gap (unif K)) ∧ OptimalExponents := proposition_1_5

/-- Theorem 9.1. For nonnegative, even, upper semicontinuous, log-concave
probability densities in dimension n ≥ 2 with covariance identity, the first
bound requires d < 1/(64n²). The second requires d < (s/16)(η/8)ⁿ with
s = 10⁻⁷/n and η = 10⁻⁶/(32n). Both have a common absolute multiplicative
constant, and both orders are sharp in each fixed dimension. -/
theorem transport :
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ f : Density n, EvenLaw f → cov f = 1 →
      (distCube f < 1 / (64 * (n : ℝ)^2) → transportSq f ≤ C * phi n (distCube f)) ∧
      (distCube f < threshold n → transportSq f ≤ C * phi n (gap f))) ∧ TransportSharp := by
  obtain ⟨c, hc, hl⟩ := density_result
  exact theorem_9_1_of_near hc (neighborhood_of_bounds hl upper)

end CubeLocal
