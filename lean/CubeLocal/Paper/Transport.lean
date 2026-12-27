-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Transport.Rates
public import CubeLocal.Proofs.Transport.FixedTV
public import CubeLocal.Proofs.PolarFactor
public import CubeLocal.Proofs.QuadraticCost
public import CubeLocal.Paper.Deductions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

open Transport

/-- Section 9.3. The polar factor is chosen before taking any coupling infimum.
The factor twelve compares total Euclidean costs directly. -/
theorem isotropic_compare {n : ℕ} {f : Density n}
    (hf : EvenLaw f) (hi : cov f = 1) (A : Frame n) :
    transportSq f ≤ 12 * w2sq (reframe A.symm f) (unif (cube n)) :=
  polar_compare polar_of_frame orthogonal_cost_bound hf hi A

/-- Theorem 9.1, upper bound in terms of total variation. -/
theorem theorem_9_1_tv (n : ℕ) (hn : 2 ≤ n) (f : Density n) (hf : EvenLaw f) (hi : cov f = 1)
    (hd : distCube f < 1 / (64 * (n : ℝ)^2)) :
    transportSq f ≤ (12 * fixedConstant) * phi n (distCube f) := by
  refine phi_from_frames hn f _ _ hd ?_
  intro A hA
  rw [← to_cube_tv] at hA ⊢
  rw [mul_assoc]
  exact (isotropic_compare hf hi A).trans
    (mul_le_mul_of_nonneg_left (fixed_cube hn (reframe_law _ hf) hA) (by norm_num))

/-- Theorem 9.1, with the gap bound deduced from the neighborhood result. -/
theorem theorem_9_1_of_near {c : ℝ} (hc : 0 < c) (hl : Neighborhood c) :
    (∃ C : ℝ, 0 < C ∧ TransportBound C) ∧ TransportSharp :=
  ⟨rates_from_tv hc (mul_pos (by norm_num) fixedConstant_pos) hl theorem_9_1_tv,
    theorem_9_1_sharp⟩

end CubeLocal
