-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import CubeLocal.Proofs.Product.Primitive

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f h : Density n} {M : ℝ}

theorem J_scale (h : Density n) (x : Space n) (u c : ℝ) :
    J h x (c*u) = c^(n+2) * J (fun y => h (c⁻¹ • y)) x u := by
  have he := intervalIntegral.smul_integral_comp_mul_left
    (fun t : ℝ => t^(n+1) * h (t⁻¹ • x)) (a := 0) (b := u) c
  rw [mul_zero,smul_eq_mul] at he
  unfold J
  rw [← he]
  simp_rw [mul_pow, mul_inv, mul_smul, mul_assoc]
  rw [intervalIntegral.integral_const_mul,pow_succ _ (n+1)]
  ring

theorem J_deriv (hh : Continuous h) (hb : ∀ x, |h x| ≤ M) (x : Space n) {u c : ℝ}
    (hu : 0 ≤ u) (hc : 0 < c) :
    HasDerivAt (fun r => J h x (r*u))
      (u^(n+2) * (c^(n+1) * h ((c*u)⁻¹ • x))) c := by
  rcases hu.eq_or_lt with rfl|hu
  · simp [J,hasDerivAt_const]
  let g := fun t : ℝ => t^(n+1)*h (t⁻¹ • x)
  have hm : Measurable g :=
    (measurable_id.pow_const _).mul (hh.measurable.comp (measurable_id.inv.smul measurable_const))
  have hi : IntervalIntegrable g volume 0 (c*u) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
    have hg : IntegrableOn (fun t : ℝ => t^(n+1)*M) (Ioc 0 (c*u)) :=
      ((continuous_id.pow _).mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    apply hg.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    change ‖g t‖ ≤ t^(n+1)*M
    simp only [g,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg ht.1.le (n+1))]
    exact mul_le_mul_of_nonneg_left (hb _) (pow_nonneg ht.1.le _)
  have hg : ContinuousAt g (c*u) := by
    unfold g
    exact (continuousAt_id.pow _).mul (hh.continuousAt.comp
      ((continuousAt_id.inv₀ (show id (c*u) ≠ 0 from (mul_pos hc hu).ne')).smul continuousAt_const))
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hg
  convert hd.comp c ((hasDerivAt_id' c).mul_const u) using 1
  · rfl
  · simp only [g,mul_pow,one_mul]
    ring

theorem differentiate_J (hh : Continuous h) (hb : ∀ x, |h x| ≤ M)
    {g u : Density n} (hg : ∀ x, 0 ≤ g x) (hu : ∀ x, 0 ≤ u x)
    (hgm : Measurable g) (hum : Measurable u)
    (hi : Integrable (fun x => g x * u x^(n+2)))
    (hi' : ∀ c : ℝ, Integrable (fun x => g x * J h x (c * u x))) :
    HasDerivAt (fun c => ∫ x, g x * J h x (c*u x))
      (∫ x, g x * u x^(n+2) * h ((u x)⁻¹ • x)) 1 := by
  let F := fun c : ℝ => fun x => g x * J h x (c*u x)
  let D := fun c : ℝ => fun x => g x * (u x^(n+2) * (c^(n+1)*h ((c*u x)⁻¹ • x)))
  have hm : Measurable (D 1) :=
    hgm.mul ((hum.pow_const _).mul (measurable_const.mul
      (hh.measurable.comp ((measurable_const.mul hum).inv.smul measurable_id))))
  have he : ∀ᵐ x : Space n, ∀ c ∈ Ioo (0:ℝ) 2, HasDerivAt (F · x) (D c x) c :=
    Eventually.of_forall fun x _ hc => (J_deriv hh hb x (hu x) hc.1).const_mul (g x)
  have hbound : ∀ᵐ x : Space n, ∀ c ∈ Ioo (0:ℝ) 2, ‖D c x‖ ≤ g x * u x^(n+2) * (2^(n+1)*M) := by
    filter_upwards with x
    intro c hc
    have hu' := pow_nonneg (hu x) (n+2)
    have hc' := pow_nonneg hc.1.le (n+1)
    simp only [D,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hg x),abs_of_nonneg hu',
      abs_of_nonneg hc',← mul_assoc]
    rw [mul_assoc (g x * _),mul_assoc (g x * _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ hc.1.le hc.2.le _) (hb _) (abs_nonneg _) (by positivity))
      (mul_nonneg (hg _) hu')
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Ioo_mem_nhds (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2))
    (Eventually.of_forall fun c => (hi' c).aestronglyMeasurable) (hi' 1)
    hm.aestronglyMeasurable hbound (hi.mul_const _) he).2
  simpa only [D,F,one_mul,one_pow,mul_assoc] using hder

theorem height_integrable (hn : 0 < n) (hf : EvenLaw f) :
    Integrable (fun y => a f y ^ (n+2)) := by
  have hm := (a_measurable hn hf).pow_const (n+2)
  refine (a_mass hn hf).1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (a_nonneg hn hf y) _)]
  exact pow_le_pow_of_le_one (a_nonneg hn hf y) (a_le hn hf y) (by omega)

/-- Inverse radial substitution against bounded continuous tests. The
moving upper endpoint comes from the vertical height on the body side
and the fixed height one on the product-density side. -/
theorem push_test (hn : 0 < n) (hf : EvenLaw f) (hh : Continuous h) (hb : ∀ x, |h x| ≤ M) :
    (∫ y, a f y ^ (n+2) * h (back f y)) = ∫ x, w f x * h x := by
  have hscale (c : ℝ) : Integrable (fun y => J h y (c * a f y)) ∧
      Integrable (fun x => w f x * J h x (c*1)) ∧
      (∫ y, J h y (c * a f y)) = ∫ x, w f x * J h x (c*1) := by
    obtain ⟨hl,hr,he⟩ := primitive_identity hn hf
      (h := fun y => h (c⁻¹ • y)) (hh.comp (show Continuous (fun y : Space n => c⁻¹ • y) by fun_prop)).measurable
      (fun y => hb _)
    simp_rw [J_scale h _ _ c, mul_left_comm (w f _) (c^(n+2))]
    rw [integral_const_mul,integral_const_mul,he]
    exact ⟨hl.const_mul _,hr.const_mul _,rfl⟩
  have hl := differentiate_J hh hb (g := fun _ => 1) (u := a f)
    (fun _ => zero_le_one) (a_nonneg hn hf) measurable_const (a_measurable hn hf)
    (by simpa using height_integrable hn hf) (fun c => by simpa using (hscale c).1)
  have hr := differentiate_J hh hb (g := w f) (u := fun _ => 1)
    (w_nonneg hf) (fun _ => zero_le_one) (w_measurable hf) measurable_const
    (by simpa using w_integrable hf) (fun c => (hscale c).2.1)
  simp only [one_mul] at hl
  have he : (fun c => ∫ y, J h y (c * a f y)) = (fun c => ∫ x, w f x * J h x (c*1)) :=
    funext fun c => (hscale c).2.2
  rw [he] at hl
  simpa [back] using hl.unique hr

end Product
end CubeLocal
