-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Normed.Group.Tannery
public import CubeLocal.Proofs.Heat.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace CubeLocal
namespace Heat

variable {n : ℕ} {t s δ B : ℝ} {g : Density n}

theorem P_integrable (hg : Integrable g (U n)) (ht : 0 < t) : Integrable (P t g) (U n) := by
  have h := (integrate_series (integrable_const (μ := U n) (1 : ℝ)) _ (P_summable hg ht)).1
  simpa only [one_mul, ← P_expansion hg ht] using h

theorem coeff_P (hg : Integrable g (U n)) (ht : 0 < t) (k : Index n) :
    coeff (P t g) k = coeff g k * damp t k := by
  unfold coeff
  simp_rw [mul_comm (P t g _) (wave k _), P_expansion hg ht]
  rw [← (integrate_series (wave_integrable k) _ (P_summable hg ht)).2.tsum_eq]
  have hw (l : Index n) : coeff (wave k) l = if k = l then 1 else 0 := orthonormal k l
  simp_rw [hw]
  simp [coeff]

theorem mean_P (hg : Integrable g (U n)) (ht : 0 < t) :
    (∫ x, P t g x ∂U n) = ∫ x, g x ∂U n := by
  simpa [coeff, damp, eigen] using coeff_P hg ht 0

theorem P_add_time (hg : Integrable g (U n)) (hs : 0 < s) (ht : 0 < t) :
    P (s + t) g = P s (P t g) := by
  ext x
  rw [P_expansion hg (add_pos hs ht), P_expansion (P_integrable hg ht) hs]
  refine tsum_congr fun k => ?_
  rw [coeff_P hg ht, damp, damp, damp, mul_add, exp_add]
  ring

/-- The inverse eigenvalue series. Its zero term vanishes for mean-zero data. -/
def inverseTerm (g : Density n) (k : Index n) := coeff g k ^ 2 / eigen k

namespace Data

theorem integral_mode_time (h : Data g δ B) (k : Index n) :
    (∫ t in Ioi 0, coeff g k ^ 2 * damp t k) = inverseTerm g k := by
  by_cases hk : k = 0
  · simp [hk, h.coeff_zero, inverseTerm]
  have hpos := rate_pos.trans_le (eigen_ge hk)
  unfold damp inverseTerm
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hpos),
      mul_zero, exp_zero, neg_div_neg_eq, ← mul_div_assoc, mul_one]

/-- Termwise integration is justified by summability at each positive time and the
time majorant already proved. In particular the series is summable. -/
theorem inverse_hasSum (h : Data g δ B) :
    HasSum (inverseTerm g) (∫ t in Ioi 0, energy g t) := by
  let F (k : Index n) (t : ℝ) := coeff g k ^ 2 * damp t k
  have he : (fun k => ∫ t in Ioi 0, F k t) = inverseTerm g :=
    funext h.integral_mode_time
  rw [← he]
  refine hasSum_integral_of_dominated_convergence F ?_ ?_ ?_ h.time_integrable ?_
  · intro k
    exact (show Continuous (F k) by unfold F damp; fun_prop).aestronglyMeasurable
  · intro k
    exact ae_of_all _ fun t => (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (damp_nonneg t k))).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h.energy_summable (le_of_lt ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (h.energy_summable (le_of_lt ht)).hasSum

theorem inverse_pairing (h : Data g δ B) :
    (∑' k, inverseTerm g k) = ∫ t in Ioi 0, ∫ x, g x * P t g x ∂U n := by
  rw [h.inverse_hasSum.tsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  exact (pairing_eq h.integrable ht).symm

theorem inverse_bound (h : Data g δ B) (hn : 2 ≤ n) :
    (∑' k, inverseTerm g k) ≤ 36 * prefactor B * phi n δ := by
  rw [h.inverse_hasSum.tsum_eq]
  exact h.time_bound hn

/-- Removal of a positive smoothing time on the inverse Laplacian side. -/
theorem inverse_smoothing_limit (h : Data g δ B) :
    Tendsto (fun ε => ∑' k, inverseTerm (P ε g) k) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' k, inverseTerm g k)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun ε k => inverseTerm (P ε g) k)
    h.inverse_hasSum.summable (fun k => ?_) ?_
  · have hc : Continuous (fun ε => (coeff g k * damp ε k) ^ 2 / eigen k) := by
      unfold damp
      fun_prop
    have he : (fun ε => (coeff g k * damp ε k) ^ 2 / eigen k) 0 = inverseTerm g k := by
      simp [inverseTerm, damp]
    rw [← he]
    refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact congrArg (fun c => c ^ 2 / eigen k) (coeff_P h.integrable hε k).symm
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    intro k
    have hε' : 0 < ε := hε
    rw [inverseTerm, inverseTerm, coeff_P h.integrable hε', Real.norm_of_nonneg
      (div_nonneg (sq_nonneg _) (eigen_nonneg k)), mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (damp_nonneg _ _) (damp_le_one hε'.le _))) (eigen_nonneg k)

end Data
end Heat
end CubeLocal
