-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Push

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f h g : Density n}

theorem law_finite (hi : Integrable g) : IsFiniteMeasure (law g) :=
  isFiniteMeasure_withDensity hi.lintegral_lt_top.ne

theorem law_integral (hm : Measurable g) (hg : ∀ x, 0 ≤ g x) (h : Density n) :
    (∫ x, h x ∂law g) = ∫ x, g x * h x := by
  rw [law,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hg _),smul_eq_mul]

theorem law_integrable (hm : Measurable g) (hg : ∀ x, 0 ≤ g x) (h : Density n) :
    Integrable h (law g) ↔ Integrable (fun x => g x * h x) := by
  rw [law,integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hg _),smul_eq_mul]

theorem back_map (hn : 0 < n) (hf : EvenLaw f) :
    (law (fun y => a f y ^ (n+2))).map (back f) = law (w f) := by
  have := law_finite (height_integrable hn hf)
  have := law_finite (w_integrable hf)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  rw [integral_map (back_measurable hn hf).aemeasurable h.continuous.aestronglyMeasurable,
    law_integral ((a_measurable hn hf).pow_const _) (fun y => pow_nonneg (a_nonneg hn hf y) _),
    law_integral (w_measurable hf) (w_nonneg hf)]
  exact push_test hn hf h.continuous (M := ‖h‖) (fun x => h.norm_coe_le_norm x)

theorem radial_push (hn : 0 < n) (hf : EvenLaw f) (hm : Measurable h) :
    (∫ x, w f x * h x) = ∫ y, a f y ^ (n+2) * h (back f y) := by
  rw [← law_integral (w_measurable hf) (w_nonneg hf),← back_map hn hf,
    integral_map (back_measurable hn hf).aemeasurable hm.aestronglyMeasurable,
    law_integral ((a_measurable hn hf).pow_const _) (fun y => pow_nonneg (a_nonneg hn hf y) _)]

theorem radial_push_integrable (hn : 0 < n) (hf : EvenLaw f) (hm : Measurable h) :
    Integrable (fun x => w f x * h x) ↔ Integrable (fun y => a f y ^ (n+2) * h (back f y)) := by
  rw [← law_integrable (w_measurable hf) (w_nonneg hf),← back_map hn hf,
    integrable_map_measure hm.aestronglyMeasurable (back_measurable hn hf).aemeasurable,
    law_integrable ((a_measurable hn hf).pow_const _) (fun y => pow_nonneg (a_nonneg hn hf y) _)]
  rfl

theorem push_map (hn : 0 < n) (hf : EvenLaw f) :
    (law (w f)).map (push f) = law (fun y => a f y ^ (n+2)) := by
  have hm : Measurable (push f) := (factor_measurable hn hf).smul measurable_id
  rw [← back_map hn hf, Measure.map_map hm (back_measurable hn hf)]
  have ha : push f ∘ back f =ᵐ[law (fun y => a f y ^ (n+2))] id := by
    change ∀ᵐ y ∂law (fun y => a f y ^ (n+2)), push f (back f y) = y
    rw [law,ae_withDensity_iff ((a_measurable hn hf).pow_const _).ennreal_ofReal]
    filter_upwards with y hy
    rcases (a_nonneg hn hf y).eq_or_lt with h|h
    · simp [← h] at hy
    exact push_back hn hf h
  rw [Measure.map_congr ha,Measure.map_id]

theorem height_mass (hn : 0 < n) (hf : EvenLaw f) :
    (∫ y, a f y ^ (n+2)) = Z f := by
  simpa [w_mass hf] using (radial_push hn hf (h := fun _ => 1) measurable_const).symm

theorem B_ge_Z (hn : 0 < n) (hf : EvenLaw f) : Z f ≤ B f := by
  rw [← height_mass hn hf, ← (a_mass hn hf).2]
  exact integral_mono (height_integrable hn hf) (a_mass hn hf).1 fun y =>
    pow_le_pow_of_le_one (a_nonneg hn hf y) (a_le hn hf y) (by omega)

theorem back_pos_ae (hn : 0 < n) (hf : EvenLaw f) :
    ∀ᵐ y : Space n, 0 < a f y → 0 < w f (back f y) := by
  have ha : ∀ᵐ x ∂law (w f), 0 < w f x := by
    rw [law,ae_withDensity_iff (w_measurable hf).ennreal_ofReal]
    exact Eventually.of_forall fun _ hx => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
  rw [← back_map hn hf] at ha
  have hb := ae_of_ae_map (back_measurable hn hf).aemeasurable ha
  rw [law,ae_withDensity_iff ((a_measurable hn hf).pow_const _).ennreal_ofReal] at hb
  filter_upwards [hb] with y hy h
  exact hy (ENNReal.ofReal_pos.mpr (pow_pos h _)).ne'

end Product
end CubeLocal
