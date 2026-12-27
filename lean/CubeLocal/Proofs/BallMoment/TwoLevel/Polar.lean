-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.TwoLevel.Radial
public import CubeLocal.Radial.TauCeti.MeasureTheory.Constructions.HaarToSphere

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n} {x : Space n} {s h : ℝ}

theorem weighted_measurable {g : Density n} (hg : Measurable g) (x : Space n) (k : ℕ) :
    Measurable (weighted g x k) :=
  (measurable_id.pow_const k).mul (hg.comp (continuous_id.smul continuous_const).measurable)

theorem weighted_w_integrable (hn : 0 < n) (hf : EvenLaw f) (hx : x ≠ 0)
    {k : ℕ} (hk : k ≤ n + 1) : IntegrableOn (weighted (w f) x k) (Ioi 0) := by
  have hm := weighted_measurable (w_measurable hf) x k
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun r : ℝ => r ^ k) (Ioc 0 1) := (continuous_id.pow k).integrableOn_Ioc
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    unfold weighted
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) (w_nonneg hf _))]
    exact mul_le_of_le_one_right (pow_nonneg hr.1.le _) (w_le_one hf _)
  · have hi := (weighted_moment hn hf hx).1.mono_set (Ioi_subset_Ioi zero_le_one)
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 := (mem_Ioi.mp hr).le
    unfold weighted
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hr1) _) (w_nonneg hf _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr1 hk) (w_nonneg hf _)

theorem weighted_Vw_integrable (hn : 0 < n) (hf : EvenLaw f) (hx : x ≠ 0) :
    IntegrableOn (weighted (fun y => V f y * w f y) x (n - 1)) (Ioi 0) := by
  have hx' : (1 / 2 : ℝ) • x ≠ 0 := smul_ne_zero (by norm_num) hx
  have hi := weighted_w_integrable hn hf hx' (show n - 1 ≤ n + 1 by omega)
  have hm := weighted_measurable ((V_measurable hf).mul (w_measurable hf)) x (n - 1)
  refine (hi.const_mul 16).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 := (mem_Ioi.mp hr).le
  have hv := V_nonneg hf (r • x)
  have hw := w_nonneg hf (r • x)
  unfold weighted
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (mul_nonneg hv hw)),
    mul_left_comm (16 : ℝ), smul_comm r (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (show V f (r • x) ≤ (2 + V f (r • x)) ^ 2 by
      nlinarith [sq_nonneg (V f (r • x))]) hw).trans (potential_bound hf _)) (pow_nonneg hr0 _)

theorem weighted_entropy_integrable (hn : 0 < n) (hf : EvenLaw f) (hx : x ≠ 0) :
    IntegrableOn (weighted (entropySide f) x (n - 1)) (Ioi 0) := by
  let p := (n : ℝ) + 2
  have hw := weighted_w_integrable hn hf hx (show n - 1 ≤ n + 1 by omega)
  have hv := weighted_Vw_integrable hn hf hx
  refine ((hw.const_mul p).add (hv.const_mul (coeff p))).congr (Eventually.of_forall fun r => ?_)
  simp only [Pi.add_apply, weighted, entropySide, p]
  ring

/-- Encode the polar Jacobian in the same ray functional as Ball's construction.
This makes the change of radial scale available before integrating in direction. -/
theorem polar_weight (hn : 0 < n) (g : Density n) (x : Space n) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (weighted g x (n - 1) r)) =
      Convex.ballBodyIntegral (n : ℝ) (fun y => g y / (n : ℝ)) x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Convex.ballBodyIntegral_def]
  refine lintegral_congr fun r => ?_
  rw [weighted, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  congr 1
  field_simp

/-- Polar comparison after normalizing the direction by the first level.
The two sides need be compared only on its boundary. -/
theorem integral_le_of_unit_rays (hn : 0 < n) (hf : EvenLaw f)
    {F G : Density n} (hF : Measurable F) (hG : Measurable G)
    (hFi : Integrable F) (hGi : Integrable G) (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x)
    (hcmp : ∀ y, UnitRay f y →
      IntegrableOn (weighted F y (n - 1)) (Ioi 0) ∧
      IntegrableOn (weighted G y (n - 1)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), weighted F y (n - 1) r) ≤
        ∫ r in Ioi (0 : ℝ), weighted G y (n - 1) r) :
    (∫ x, F x) ≤ ∫ x, G x := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hGn),
    ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall hFn),
    ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall hGn),
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hF.ennreal_ofReal,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hG.ennreal_ofReal]
  refine lintegral_mono fun u => ?_
  have hx : (u : Space n) ≠ 0 := by
    have h := u.property
    intro h0
    simp [h0] at h
  have heq (g : Density n) :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ (Space n) - 1)) *
        ENNReal.ofReal (g (r • (u : Space n)))) =
        Convex.ballBodyIntegral (n : ℝ) (fun y => g y / (n : ℝ)) (u : Space n) := by
    rw [← polar_weight hn]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [Space, Module.finrank_pi, Fintype.card_fin, weighted,
      ENNReal.ofReal_mul (pow_nonneg (mem_Ioi.mp hr).le _)]
  obtain ⟨a, y, ha, hy, huy⟩ := unitRay_exists hf hx
  rw [heq F, heq G, huy, Convex.ballBodyIntegral_smul ha, Convex.ballBodyIntegral_smul ha]
  apply mul_le_mul_right
  obtain ⟨hi, hj, hle⟩ := hcmp y hy
  rw [← polar_weight hn F, ← polar_weight hn G,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
      mul_nonneg (pow_nonneg (mem_Ioi.mp hr).le _) (hFn _)),
    ← ofReal_integral_eq_lintegral_ofReal hj (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
      mul_nonneg (pow_nonneg (mem_Ioi.mp hr).le _) (hGn _))]
  exact ENNReal.ofReal_le_ofReal hle

end BallMoment
end CubeLocal
