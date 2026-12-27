-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.Moments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n}

theorem support_convex (hf : EvenLaw f) : Convex ℝ (Function.support f) := by
  have heq : Function.support f = Function.support (fun x => ENNReal.ofReal (f x)) := by
    ext x
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact ⟨fun h => lt_of_le_of_ne (hf.nonneg x) (Ne.symm h), fun h => h.ne'⟩
  rw [heq]
  exact (logConcave_ofReal hf.concave hf.nonneg).convex_support

theorem support_interior (hf : EvenLaw f) : (interior (Function.support f)).Nonempty :=
  interior_of_volume (support_convex hf)
    ((integral_pos_iff_support_of_nonneg hf.nonneg hf.integrable).mp (by rw [hf.mass]; norm_num))

/-- Zero expected potential forces the density to attain its peak on its
whole support. Convexity and upper semicontinuity recover the boundary. -/
theorem support_eq_peak (hf : EvenLaw f) (he : (∫ x, V f x * f x) = 0) :
    Function.support f = {x | f 0 ≤ f x} := by
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (V_nonneg hf x) (hf.nonneg x)) (Vf_integrable hf)).mp he
  have hsub : interior (Function.support f) ⊆ {x | f 0 ≤ f x} := by
    intro x hx
    by_contra h
    have hne : (interior (Function.support f) ∩ {y | f 0 ≤ f y}ᶜ).Nonempty := ⟨x, hx, h⟩
    have hp := (isOpen_interior.inter (closed_superlevel hf _).isOpen_compl).measure_pos volume hne
    apply hp.ne'
    apply measure_mono_null _ (ae_iff.mp hae)
    intro y hy
    have hy0 := lt_of_le_of_ne (hf.nonneg y) (Ne.symm (interior_subset hy.1))
    have hy1 : w f y < 1 := (div_lt_one (peak_pos hf)).mpr (lt_of_not_ge hy.2)
    exact (mul_pos (neg_pos.mpr (Real.log_neg (w_pos hf hy0) hy1)) hy0).ne'
  refine Subset.antisymm ?_ (fun x hx => ((peak_pos hf).trans_le hx).ne')
  have hc := closure_minimal hsub (closed_superlevel hf _)
  rw [(support_convex hf).closure_interior_eq_closure_of_nonempty_interior (support_interior hf)] at hc
  exact subset_closure.trans hc

theorem w_eq_one_of_mem (hf : EvenLaw f) (he : (∫ x, V f x * f x) = 0)
    {x : Space n} (hx : x ∈ Function.support f) : w f x = 1 := by
  rw [support_eq_peak hf he] at hx
  exact le_antisymm (w_le_one hf x) ((one_le_div (peak_pos hf)).mpr hx)

theorem support_body (hf : EvenLaw f) (he : (∫ x, V f x * f x) = 0) :
    Body (Function.support f) := by
  refine ⟨?_, support_convex hf, support_interior hf, fun x hx => ?_⟩
  · rw [support_eq_peak hf he]
    exact Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨closed_superlevel hf _, bounded_superlevel hf (peak_pos hf)⟩
  · simpa only [Function.mem_support, hf.even] using hx

theorem support_volume (hf : EvenLaw f) (he : (∫ x, V f x * f x) = 0) :
    vol (Function.support f) = Z f := by
  have h : w f = (Function.support f).indicator (fun _ => 1) := by
    ext x
    by_cases hx : x ∈ Function.support f
    · rw [indicator_of_mem hx, w_eq_one_of_mem hf he hx]
    · rw [indicator_of_notMem hx, w, Function.notMem_support.mp hx, zero_div]
  have hm := w_mass hf
  rw [h, integral_indicator (support_body hf he).compact.isClosed.measurableSet,
    setIntegral_const, smul_eq_mul, mul_one] at hm
  exact hm

theorem uniform_support (hf : EvenLaw f) (he : (∫ x, V f x * f x) = 0) :
    f = unif (Function.support f) := by
  ext x
  by_cases hx : x ∈ Function.support f
  · rw [unif, indicator_of_mem hx, support_volume hf he, Z, one_div, inv_inv]
    exact (hf.maximum x).antisymm (show x ∈ {y | f 0 ≤ f y} by rwa [← support_eq_peak hf he])
  · rw [unif, indicator_of_notMem hx]
    exact Function.notMem_support.mp hx

/-- Even almost-everywhere agreement with a constant on a set suffices for the
converse. Half-scale log concavity rules out a larger peak at the origin. -/
theorem Vf_zero_of_uniform (hf : EvenLaw f) {K : Set (Space n)} (he : f =ᵐ[volume] unif K) :
    (∫ x, V f x * f x) = 0 := by
  have hae := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space n))
    (by norm_num : (1 / 2 : ℝ) ≠ 0)).ae he
  suffices (fun x => V f x * f x) =ᵐ[volume] (fun _ => 0) by
    rw [integral_congr_ae this, integral_zero]
  filter_upwards [he, hae] with x hx hx'
  rcases (hf.nonneg x).eq_or_lt with hx0 | hx0
  · exact mul_eq_zero_of_right _ hx0.symm
  have hxK : x ∈ K := by
    by_contra h
    rw [hx, unif, indicator_of_notMem h] at hx0
    exact hx0.false
  have hle : w f ((1 / 2 : ℝ) • x) ≤ w f x := by
    apply div_le_div_of_nonneg_right _ (peak_pos hf).le
    rw [hx, hx', unif, indicator_of_mem hxK]
    by_cases h : (1 / 2 : ℝ) • x ∈ K
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact inv_nonneg.mpr ENNReal.toReal_nonneg
  have hw : w f x = 1 := by
    refine (w_le_one hf x).eq_or_lt.resolve_right fun hlt => ?_
    exact (Real.self_lt_rpow_of_lt_one (w_pos hf hx0) hlt (by norm_num : (1 / 2 : ℝ) < 1)).not_ge
      ((w_smul hf x (by norm_num) (by norm_num)).trans hle)
  simp [V, hw]

theorem Vf_zero_iff_uniform (hf : EvenLaw f) :
    (∫ x, V f x * f x) = 0 ↔ ∃ K, Body K ∧ f =ᵐ[volume] unif K :=
  ⟨fun he => ⟨_, support_body hf he, (uniform_support hf he).eventuallyEq⟩,
    fun ⟨_, _, he⟩ => Vf_zero_of_uniform hf he⟩

end BallMoment
end CubeLocal
