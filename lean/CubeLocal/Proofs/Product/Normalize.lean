-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Overlap
public import CubeLocal.Proofs.TvSplit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n} {P : Set (Space n)} {b C : ℝ}

theorem common_min (hP : Body P) (hb : 0 < b) (hf : EvenLaw f) (x : Space n) :
    common f P b x = min (w f x) ((b^(n+2) * vol P) * unif (starBox P b) x) := by
  by_cases hx : x ∈ starBox P b
  · rw [common, indicator_of_mem hx,unif,indicator_of_mem hx]
    congr 1
    rw [starBox,vol_scaled (inv_pos.mpr hb).le,inv_pow]
    have hv := hP.vol_pos
    rw [show 2*n+2 = n+2+n by omega,pow_add b (n+2)]
    field_simp
  · simp [common,unif,hx,min_eq_right (w_nonneg hf x)]

private theorem norm_point (hf : EvenLaw f) (hP : Body P) (hb : 0 < b) (x : Space n) :
    Z f * |f x - unif (starBox P b) x| ≤ w f x +
      (b^(n+2)*vol P + |Z f-b^(n+2)*vol P|) * unif (starBox P b) x - 2*common f P b x := by
  have hz := Z_pos hf
  let m := b^(n+2) * vol P
  let u := unif (starBox P b) x
  have h0 : 0 ≤ u := (star_body hP hb).evenLaw.nonneg _
  have h1 : common f P b x ≤ m * u := by rw [common_min hP hb hf];exact min_le_right _ _
  have h2 := (common_bounds hf P hb x).2
  rw [← abs_of_pos hz,← abs_mul,abs_of_pos hz,mul_sub,mul_comm (Z f) (f x),← w_eq]
  change |w f x - Z f * u| ≤ w f x + (m + |Z f-m|)*u - 2*common f P b x
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (le_abs_self (Z f-m)) h0,h2]
  · linarith only [mul_le_mul_of_nonneg_right (neg_le_abs (Z f-m)) h0,h1]

theorem normalize (hf : EvenLaw f) (hP : Body P) (hb : 0 < b) :
    Z f * tv f (unif (starBox P b)) ≤
      Z f - (∫ x, common f P b x) + |Z f-b^(n+2)*vol P| := by
  have hi := (star_body hP hb).evenLaw
  let m := b^(n+2)*vol P
  have hi1 := (hf.integrable.sub hi.integrable).abs.const_mul (Z f)
  have hi2 := (w_integrable hf).add (hi.integrable.const_mul (m + |Z f-m|))
  have hi3 := (common_integrable hf hP hb).const_mul 2
  have h := integral_mono hi1 (hi2.sub hi3) (norm_point hf hP hb)
  erw [integral_const_mul,integral_sub hi2 hi3,
    integral_add (w_integrable hf) (hi.integrable.const_mul _),
    integral_const_mul,integral_const_mul, w_mass hf,hi.mass,mul_one] at h
  simp only [Pi.sub_apply] at h
  change Z f * ((∫ x, |f x - unif (starBox P b) x|)/2) ≤
    Z f - (∫ x, common f P b x) + |Z f-m|
  linarith only [h, neg_le_abs (Z f-m)]

theorem tv_estimate (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) (hP : Body P)
    (hl : lo n ≤ b) (hu : b ≤ hi n) :
    Z f * tv f (unif (starBox P b)) ≤ 103695 * E₀ f P b + Z f * Δ f := by
  linarith only [normalize hf hP ((lo_pos hn).trans_le hl),
    mass_difference hn hf hP hl hu,overlap_bound hn hf hs hP hl hu]

/-- The actual approximating frame, obtained by dividing the horizontal
frame by the vertical scale. -/
theorem product_witness (hc : 0 < C) (fit : Fitted C) (hn : 2 ≤ n)
    (hf : EvenLaw f) (hs : Levels f) :
    ∃ U : Frame n, tv f (unif (U '' cube n)) ≤ (414780*C+1) * gap f := by
  obtain ⟨U,b,hl,hu,hg,hE⟩ := approximation hc fit hn hf hs
  have hb := (lo_pos hn).trans_le hl
  have hP := frame_cube U
  refine ⟨U.trans (scale _ (inv_pos.mpr hb)),?_⟩
  rw [show (U.trans (scale _ (inv_pos.mpr hb))) '' cube n = starBox (U '' cube n) b by
    rw [starBox,dilate, Set.image_image];rfl]
  have hz := Z_pos hf
  have h1 : tv f (unif (starBox (U '' cube n) b)) ≤ 414780*C*gap (unif (L (Y f))) + Δ f := by
    apply (mul_le_mul_iff_right₀ hz).mp
    linarith only [tv_estimate hn hf hs hP hl hu,hE]
  have hΔ := product_delta hn hf hs
  have hp := product_gap (by omega) hf
  have h2 : gap (unif (L (Y f))) ≤ gap f := by linarith
  linarith only [h1, mul_le_mul_of_nonneg_left h2 hc.le, hp, hg, hΔ]

theorem uniform_gap (hu : uniformImage f) : gap f = 0 := by
  obtain ⟨U,hU⟩ := hu
  have he : entropy f = entropy (unif (U '' cube n)) := by
    apply congrArg Neg.neg
    exact integral_congr_ae (hU.mono (fun x hx => by dsimp only; rw [hx]))
  have hv : cov f = cov (unif (U '' cube n)) := by
    ext i j
    rw [cov,cov,Matrix.of_apply,Matrix.of_apply]
    exact integral_congr_ae (hU.mono (fun x hx => by dsimp only; rw [hx]))
  rw [gap,he,hv,← gap,RadialGap.gap_image (cube_body n) U,gap_cube]

theorem witness_bound (hc : 0 < C) (hf : EvenLaw f)
    (hw : ∃ U : Frame n, tv f (unif (U '' cube n)) ≤ (414780*C+1)*gap f) :
    (414780*C+1)⁻¹ * distCube f ≤ gap f ∧ (gap f = 0 ↔ uniformImage f) := by
  obtain ⟨U,hu⟩ := hw
  refine ⟨(inv_mul_le_iff₀ (by positivity)).mpr ((distCube_le f U).trans hu), ?_,uniform_gap⟩
  intro hz
  rw [hz,mul_zero] at hu
  exact ⟨U,(tv_zero_iff hf.mass (frame_cube U).evenLaw.mass).mp
    (hu.antisymm (tv_nonneg _ _))⟩

end Product
end CubeLocal
