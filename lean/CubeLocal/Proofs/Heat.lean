-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Heat.Limit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace CubeLocal
namespace Heat

/-!
## Neumann heat estimates for §9.2

* `time_split` accepts only pointwise estimates and measurability, and proves
  integrability as well as the dimension-uniform bound.
* `Data.pairing_bound` proves the bound directly for the cosine product kernel,
  starting from mean zero, L¹ and L∞ control.
* `returned_time_bound` uses the density and TV estimates from §9.1.
* `TransportComparison` states the separate continuity equation task.
  None of the time, kernel or smoothing estimates use that proposition.
-/

variable {n : ℕ} {δ A C₀ : ℝ} {z g : Density n}

/-- Quantitative time split for the two displayed pointwise estimates of §9.2. -/
theorem time_split (hn : 2 ≤ n) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hC : 1 ≤ C₀)
    {E : ℝ → ℝ} (h : Estimates n δ A C₀ E) :
    IntegrableOn E (Ioi 0) ∧ (∫ t in Ioi 0, E t) ≤ 4 * A * C₀ ^ 2 * phi n δ :=
  ⟨h.integrable hA hδ hC, h.integral_le hn hA hδ hC⟩

/-- All the smoothed full densities are nonnegative and normalized. -/
theorem smoothed_density (hg : Integrable g (U n)) (hmean : (∫ x, g x ∂U n) = 0)
    (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x) {t : ℝ} (ht : 0 < t) :
    (∀ x, 0 ≤ 1 + P t g x) ∧ (∫ x, 1 + P t g x ∂U n) = 1 := by
  refine ⟨one_add_P_nonneg ht hg hpos, ?_⟩
  rw [integral_add (integrable_const _) (P_integrable hg ht), mean_P hg ht, hmean]
  simp

/-- Convergence against continuous tests expressed in the original Lebesgue
coordinates of the returned density. -/
theorem returned_weak_limit (hn : 2 ≤ n) (hm : (∫ x, z x) = 1)
    (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ returnedFactor n * unif (cube n) x)
    (htv : tv z (unif (cube n)) ≤ 2 * δ) {f : Density n} (hf : Continuous f) :
    Tendsto (fun t => ∫ x, f x * (1 + P t (perturbation z) x) ∂U n)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, f x * z x)) := by
  let g := perturbation z
  have hg : Integrable g (U n) := (returned_data hn hm hz htv).integrable
  have hi := continuous_integrable_U hf
  obtain ⟨C, hC⟩ := (cube_body n).compact.exists_bound_of_continuousOn hf.continuousOn
  have hb : ∀ᵐ x ∂U n, ‖f x‖ ≤ C := (ae_cube n).mono fun x hx => hC x hx
  have he : (∫ x, f x * z x) = (∫ x, f x ∂U n) + ∫ x, f x * g x ∂U n := by
    rw [← integral_add hi (hg.bdd_mul hi.aestronglyMeasurable hb), integral_U]
    refine integral_congr_ae ?_
    filter_upwards [perturbation_eq hz] with x hx
    change g x * unif (cube n) x = z x - unif (cube n) x at hx
    rw [add_mul, mul_assoc, hx]
    ring
  rw [he]
  refine (tendsto_const_nhds.add (weak_limit hg hf)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp_rw [mul_add, mul_one]
  exact (integral_add hi ((P_integrable hg ht).bdd_mul hi.aestronglyMeasurable hb)).symm

/-- The separate transport comparison in §9.2, for the continuity equation proof.
This is a proposition to prove for z, with no presupposed transport estimate. -/
def TransportComparison (z : Density n) : Prop :=
  w2sq z (unif (cube n)) ≤ 4 *
    ∫ t in Ioi 0, ∫ x, perturbation z x * P t (perturbation z) x ∂U n

theorem comparison_iff_inverse {B : ℝ} (h : Data (perturbation z) δ B) :
    TransportComparison z ↔
      w2sq z (unif (cube n)) ≤ 4 * ∑' k, inverseTerm (perturbation z) k := by
  rw [TransportComparison, h.inverse_pairing]

/-- Conditional consequence for the returned law. The comparison is used only here. -/
theorem returned_w2sq_of_comparison (hn : 2 ≤ n) (hm : (∫ x, z x) = 1)
    (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ returnedFactor n * unif (cube n) x)
    (htv : tv z (unif (cube n)) ≤ 2 * δ) (hc : TransportComparison z) :
    w2sq z (unif (cube n)) ≤ 4 * timeConstant * phi n δ := by
  rw [mul_assoc]
  exact le_trans hc (mul_le_mul_of_nonneg_left (returned_time_bound hn hm hz htv) (by norm_num))

end Heat
end CubeLocal
