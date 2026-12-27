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

/-- The same radial set can be used with the normalized density directly. -/
theorem L_eq_ballBody (hf : EvenLaw f) :
    L f = Convex.ballBody ((n : ℝ) + 2) f := by
  have hi (p : ℝ) (x : Space n) : Convex.ballBodyIntegral p (w f) x =
      Convex.ballBodyIntegral p f x * ENNReal.ofReal (Z f) := by
    rw [Convex.ballBodyIntegral_def, Convex.ballBodyIntegral_def,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    rw [w_eq, ← mul_assoc, ENNReal.ofReal_mul' (Z_pos hf).le]
  ext x
  rw [L, Convex.mem_ballBody_iff, Convex.mem_ballBody_iff, hi, w_eq,
    ENNReal.ofReal_mul' (Z_pos hf).le, ENNReal.mul_le_mul_iff_left
      (ENNReal.ofReal_pos.mpr (Z_pos hf)).ne' ENNReal.ofReal_ne_top]

/-- A divergent ray would put arbitrarily large multiples of its direction in L. -/
theorem ray_finite (hn : 0 < n) (hf : EvenLaw f) {x : Space n} (hx : x ≠ 0) :
    Convex.ballBodyIntegral ((n : ℝ) + 2) (w f) x < ⊤ := by
  by_contra! h
  obtain ⟨R, hR⟩ := (body hn hf).compact.isBounded.exists_norm_le
  have hx' := norm_pos_iff.mpr hx
  let t := (|R| + 1) / ‖x‖
  have ht : 0 < t := by unfold t; positivity
  have hmem : t • x ∈ L f :=
    (Convex.smul_mem_ballBody_iff ht).mpr (le_top.trans h)
  have hb := hR _ hmem
  rw [norm_smul, Real.norm_of_nonneg ht.le, show t = _ / ‖x‖ from rfl,
    div_mul_cancel₀ _ hx'.ne'] at hb
  linarith [le_abs_self R]

/-- The radial function from Lemma 5.1, intended for nonzero directions. -/
def rho (f : Density n) (x : Space n) : ℝ :=
  (Convex.ballBodyIntegral ((n : ℝ) + 2) (w f) x).toReal ^ ((n : ℝ) + 2)⁻¹

theorem smul_mem_iff (hn : 0 < n) (hf : EvenLaw f) {x : Space n} (hx : x ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) : r • x ∈ L f ↔ r ≤ rho f x := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_smul]
    exact iff_of_true (interior_subset (zero_interior hn hf))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  rw [L, Convex.smul_mem_ballBody_iff hr, w_zero hf, mul_one, rho,
    Real.le_rpow_inv_iff_of_pos hr.le ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ray_finite hn hf hx).ne]

theorem rho_pos (hn : 0 < n) (hf : EvenLaw f) {x : Space n} (hx : x ≠ 0) :
    0 < rho f x := by
  have ht : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hm : ∀ᶠ r : ℝ in 𝓝[>] 0, r • x ∈ L f :=
    ht (mem_interior_iff_mem_nhds.mp (zero_interior hn hf))
  obtain ⟨r, hr, hr'⟩ := (hr.and hm).exists
  exact lt_of_lt_of_le hr ((smul_mem_iff hn hf hx hr.le).mp hr')

theorem ray_integrable (hn : 0 < n) (hf : EvenLaw f) {x : Space n} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ => t ^ (((n : ℝ) + 2) - 1) * w f (t • x)) (Ioi 0) := by
  let p := (n : ℝ) + 2
  have hp : 0 < p := by unfold p; positivity
  have hm : Measurable (fun t : ℝ => p * t ^ (p - 1) * w f (t • x)) :=
    (measurable_const.mul (measurable_id.pow_const _)).mul
      ((w_measurable hf).comp (continuous_id.smul continuous_const).measurable)
  have hi : IntegrableOn (fun t : ℝ => p * t ^ (p - 1) * w f (t • x)) (Ioi 0) := by
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).mpr (ray_finite hn hf hx)⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _)) (w_nonneg hf _)
  refine (Integrable.const_mul hi p⁻¹).congr (Eventually.of_forall fun t => ?_)
  simp only [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul, p]

/-- Real polar identity on every ray, with integrability proved above. -/
theorem rho_rpow (hn : 0 < n) (hf : EvenLaw f) {x : Space n} (hx : x ≠ 0) :
    rho f x ^ ((n : ℝ) + 2) =
      ((n : ℝ) + 2) * ∫ t in Ioi (0 : ℝ), t ^ (((n : ℝ) + 2) - 1) * w f (t • x) := by
  rw [rho, Real.rpow_inv_rpow ENNReal.toReal_nonneg (by positivity), ← integral_const_mul,
    integral_eq_lintegral_of_nonneg_ae _
      ((ray_integrable hn hf hx).aestronglyMeasurable.const_mul _)]
  · simp only [Convex.ballBodyIntegral_def, mul_assoc]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (by positivity) (mul_nonneg
      (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (w_nonneg hf _))

end BallMoment
end CubeLocal
