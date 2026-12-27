-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import CubeLocal.Proofs.Return.Domination

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Return

variable {n : ℕ} {f : Density n} {δ : ℝ}

/-- A Lebesgue density of the actual second marginal. -/
def density (f : Density n) : Density n := fun y => ((target f).rnDeriv volume y).toReal

theorem density_meas (f : Density n) : Measurable (density f) :=
  (Measure.measurable_rnDeriv (target f) volume).ennreal_toReal

theorem density_nonneg (f : Density n) (x : Space n) : 0 ≤ density f x :=
  ENNReal.toReal_nonneg

theorem density_integrable (hf : EvenLaw f) : Integrable (density f) := by
  let : IsProbabilityMeasure (target f) := target_prob hf
  exact Measure.integrable_toReal_rnDeriv

theorem Data.law_density (D : Data f δ) : law (density f) = target f := by
  let : IsProbabilityMeasure (target f) := target_prob D.hf
  have hu : target f ≤ ENNReal.ofReal (Heat.returnedFactor n) • Heat.U n := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [smul_apply, smul_eq_mul]
    exact D.target_upper hS
  have hac : target f ≪ volume := (Measure.absolutelyContinuous_of_le_smul hu).trans
    (withDensity_absolutelyContinuous volume _)
  refine Eq.trans (withDensity_congr_ae ?_) ((target f).withDensity_rnDeriv_eq volume hac)
  filter_upwards [(target f).rnDeriv_ne_top volume] with x hx
  exact ENNReal.ofReal_toReal hx

theorem Data.density_mass (D : Data f δ) : (∫ x, density f x) = 1 := by
  let : IsProbabilityMeasure (target f) := target_prob D.hf
  have h : law (density f) univ = 1 := by rw [D.law_density, measure_univ]
  rw [law_apply MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
    (density_integrable D.hf) (Eventually.of_forall (density_nonneg f))] at h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (density_nonneg f)), ENNReal.toReal_one]
    using congrArg ENNReal.toReal h

theorem Data.density_upper (D : Data f δ) :
    ∀ᵐ x, 0 ≤ density f x ∧ density f x ≤ Heat.returnedFactor n * unif (cube n) x := by
  have hM := returnedFactor_nonneg n
  have he : (fun x => ENNReal.ofReal (density f x)) ≤ᵐ[volume]
      (fun x => ENNReal.ofReal (Heat.returnedFactor n * unif (cube n) x)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (density_meas f).ennreal_ofReal
    intro S hS _
    rw [← law_apply hS, D.law_density]
    simp_rw [ENNReal.ofReal_mul hM]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← law_apply hS]
    exact D.target_upper hS
  filter_upwards [he] with x hx
  exact ⟨density_nonneg _ _, (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hM (unif_nonneg n x))).mp hx⟩

theorem Data.density_lower (D : Data f δ) : ∀ᵐ x, x ∈ cube n → f x ≤ density f x := by
  have he : (cube n).indicator (fun x => ENNReal.ofReal (f x)) ≤ᵐ[volume]
      (fun x => ENNReal.ofReal (density f x)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (D.hf.usc.measurable.ennreal_ofReal.indicator (cube_measurable n))
    intro S hS _
    rw [lintegral_indicator (cube_measurable n), Measure.restrict_restrict (cube_measurable n),
      inter_comm, ← law_apply (hS.inter (cube_measurable n)), ← law_apply hS, D.law_density]
    exact target_lower f hS
  filter_upwards [he] with x hx
  intro hc
  rw [indicator_of_mem hc] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (density_nonneg f x)).mp hx

/-- The deficit from uniform can only decrease. This gives the sharper bound δ. -/
theorem Data.density_tv (D : Data f δ) : tv (density f) (unif (cube n)) ≤ δ := by
  have hu := (cube_body n).evenLaw
  rw [← D.eq, ← tv_pos_part D.density_mass hu.mass, ← tv_pos_part D.hf.mass hu.mass]
  apply integral_mono_ae (positive_integrable hu.integrable (density_integrable D.hf))
    (positive_integrable hu.integrable D.hf.integrable)
  filter_upwards [D.density_lower] with x hx
  by_cases hc : x ∈ cube n
  · exact max_le_max (sub_le_sub le_rfl (hx hc)) le_rfl
  · have hz : unif (cube n) x = 0 := by simp [unif, hc]
    rw [hz, max_eq_right (sub_nonpos.mpr (density_nonneg f x))]
    exact le_max_right _ _

end Return
end CubeLocal
