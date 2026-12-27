-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Powers

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n} {P : Set (Space n)} {b : ℝ}

def starBox (P : Set (Space n)) (b : ℝ) := dilate b⁻¹ P

def common (f : Density n) (P : Set (Space n)) (b : ℝ) : Density n :=
  (starBox P b).indicator (fun x => min (w f x) (b^(2*n+2)))

def high (f : Density n) (b : ℝ) := {x | b ≤ factor f x}
def testHi (f : Density n) (P : Set (Space n)) (b : ℝ) :=
  (high f b).indicator (fun x => common f P b x / w f x)
def partLo (f : Density n) (P : Set (Space n)) (b : ℝ) := (high f b)ᶜ.indicator (common f P b)

def combined (f : Density n) (P : Set (Space n)) (b : ℝ) (y : Space n) :=
  a f y ^ (n+2) * testHi f P b (back f y) +
    (b^n)⁻¹ * partLo f P b (b⁻¹ • y)

theorem star_body (hP : Body P) (hb : 0 < b) : Body (starBox P b) :=
  hP.frame (scale _ (inv_pos.mpr hb))

theorem star_mem (hb : 0 < b) (x : Space n) : x ∈ starBox P b ↔ b • x ∈ P := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    dsimp only
    rwa [smul_inv_smul₀ hb.ne']
  · exact fun hx => ⟨_,hx,inv_smul_smul₀ hb.ne' _⟩

theorem common_bounds (hf : EvenLaw f) (P : Set (Space n)) (hb : 0 < b) (x : Space n) :
    0 ≤ common f P b x ∧ common f P b x ≤ w f x := by
  have hx := w_nonneg hf x
  by_cases h : x ∈ starBox P b
  · rw [common,indicator_of_mem h]
    exact ⟨le_min hx (by positivity),min_le_left _ _⟩
  · rw [common,indicator_of_notMem h];exact ⟨le_rfl,hx⟩

theorem common_meas (hf : EvenLaw f) (hP : Body P) (hb : 0 < b) :
    Measurable (common f P b) :=
  ((w_measurable hf).min measurable_const).indicator (star_body hP hb).compact.measurableSet

theorem common_integrable (hf : EvenLaw f) (hP : Body P) (hb : 0 < b) :
    Integrable (common f P b) := by
  apply (w_integrable hf).mono' (common_meas hf hP hb).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (common_bounds hf P hb x).1]
  exact (common_bounds hf P hb x).2

theorem combined_nonneg (hn : 0 < n) (hf : EvenLaw f) (P : Set (Space n)) (hb : 0 < b)
    (y : Space n) : 0 ≤ combined f P b y := by
  apply add_nonneg
  · apply mul_nonneg (pow_nonneg (a_nonneg hn hf y) _)
    exact indicator_nonneg (fun x _ => div_nonneg (common_bounds hf P hb x).1 (w_nonneg hf x)) _
  · apply mul_nonneg (by positivity : 0 ≤ (b^n)⁻¹)
    exact indicator_nonneg (fun x _ => (common_bounds hf P hb x).1) _

/-- Split at factor b in the original space. Pull the upper part back
by the height law and use a constant dilation on the lower part. -/
theorem overlap_change (hn : 0 < n) (hf : EvenLaw f) (hP : Body P) (hb : 0 < b) :
    Integrable (combined f P b) ∧ (∫ y, combined f P b y) = ∫ x, common f P b x := by
  have hm : MeasurableSet (high f b) :=
    measurableSet_le measurable_const (factor_measurable hn hf)
  have ht : Measurable (testHi f P b) :=
    ((common_meas hf hP hb).div (w_measurable hf)).indicator hm
  have hcomm := common_integrable hf hP hb
  have he : (fun x => w f x * testHi f P b x) = (high f b).indicator (common f P b) := by
    funext x
    by_cases hx : x ∈ high f b
    · rw [testHi,indicator_of_mem hx,indicator_of_mem hx]
      by_cases hw : w f x = 0
      · have h0 := le_antisymm ((common_bounds hf P hb x).2.trans_eq hw) (common_bounds hf P hb x).1
        rw [hw,zero_mul,h0]
      · exact mul_div_cancel₀ _ hw
    · simp [testHi,hx]
  have htop := (radial_push_integrable hn hf ht).mp (he.symm ▸ hcomm.indicator hm)
  have hlo : Integrable (partLo f P b) := hcomm.indicator hm.compl
  have hbot := (hlo.comp_smul (inv_pos.mpr hb).ne').const_mul (b^n)⁻¹
  refine ⟨htop.add hbot,?_⟩
  unfold combined
  rw [integral_add htop hbot,← radial_push hn hf ht,he,integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg _ _ hb.le, smul_eq_mul,
    show Module.finrank ℝ (Space n) = n by simp [Space], inv_mul_cancel_left₀ (pow_ne_zero _ hb.ne'),
    partLo,integral_indicator hm,integral_indicator hm.compl,integral_add_compl hm hcomm]

theorem high_mem (hP : Body P) (hb : 0 < b) {y : Space n} (hy : y ∈ P) (ha : b ≤ a f y) :
    back f y ∈ starBox P b := by
  have hp := hb.trans_le ha
  rw [star_mem hb,back,smul_smul,← div_eq_mul_inv]
  have ht := (div_le_one hp).mpr ha
  have hv := hP.convex hy (interior_subset (RadialGap.origin_interior hP))
    (div_pos hb hp).le (sub_nonneg.mpr ht) (add_sub_cancel _ _)
  simpa using hv

theorem high_lower (hn : 0 < n) (hf : EvenLaw f) (hP : Body P) (hb : 0 < b)
    {y : Space n} (hy : y ∈ P) (ha : b ≤ a f y) :
    a f y ^ (n+2) * (min (w f (back f y)) (b^(2*n+2)) / w f (back f y)) ≤
    combined f P b y := by
  have hx : back f y ∈ high f b := ha.trans_eq (factor_back hn hf (hb.trans_le ha)).symm
  rw [combined,testHi,indicator_of_mem hx,common,indicator_of_mem (high_mem hP hb hy ha)]
  apply le_add_of_nonneg_right
  exact mul_nonneg (by positivity) (indicator_nonneg (fun x _ => (common_bounds hf P hb x).1) _)

theorem low_lower (hn : 0 < n) (hf : EvenLaw f) (P : Set (Space n)) (hb : 0 < b)
    {y : Space n} (hy : y ∈ P) (ha : 0 < a f y) (hl : a f y < b) :
    (b^n)⁻¹ * w f (back f y) ≤ combined f P b y := by
  have hh : b⁻¹ • y ∉ high f b := fun hx => hl.not_ge
    ((section_iff hn hf y hb).mp ((section_factor hn hf y hb).mpr hx))
  have hs : b⁻¹ • y ∈ starBox P b := ⟨y,hy,rfl⟩
  have hw : w f (back f y) ≤ w f (b⁻¹ • y) := by
    have hw := w_contract hf (back f y) (div_pos ha hb).le ((div_le_one hb).mpr hl.le)
    rwa [back,smul_smul,div_eq_mul_inv,mul_comm (a f y),mul_assoc,mul_inv_cancel₀ ha.ne',mul_one] at hw
  apply le_trans _ (le_add_of_nonneg_left
    (show 0 ≤ a f y ^ (n+2) * testHi f P b (back f y) from
      mul_nonneg (pow_nonneg ha.le _)
        (indicator_nonneg (fun x _ => div_nonneg (common_bounds hf P hb x).1 (w_nonneg hf x)) _)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [partLo,indicator_of_mem hh,common,indicator_of_mem hs]
  exact le_min hw ((w_back hn hf ha).trans (pow_le_pow_left₀ ha.le hl.le _))

theorem overlap_point (hn : 2 ≤ n) (hf : EvenLaw f) (hP : Body P) (hb : 0 < b) :
    ∀ᵐ y ∂volume, a f y ^ (n+2) ≤ combined f P b y + 3 * err f P b y +
      a f y ^ (n+2) * R f y := by
  have hn0 : 0 < n := by omega
  filter_upwards [back_pos_ae hn0 hf] with y hw
  have he : 0 ≤ err f P b y := abs_nonneg _
  have hc := combined_nonneg hn0 hf P hb y
  rcases (a_nonneg hn0 hf y).eq_or_lt with h|h
  · rw [← h,zero_pow (by omega : n+2 ≠ 0)]
    linarith
  have hr := R_nonneg hn0 hf h (hw h)
  have hr' := mul_nonneg (pow_nonneg h.le (n+2)) hr
  by_cases hy : y ∈ P
  · have herr : err f P b y = |a f y ^ n - b^n| := by simp [err,target,hy]
    rw [herr] at he ⊢
    rcases le_or_gt b (a f y) with ha|ha
    · linarith only [hr',high_lower hn0 hf hP hb hy ha,
        high_cost hn h (a_le hn0 hf y) hb ha (hw h) (w_back hn0 hf h)]
    · linarith only [he,low_lower hn0 hf P hb hy h ha,
        low_cost n h (a_le hn0 hf y) ha (hw h) (r := R f y) rfl hr]
  · have herr : err f P b y = a f y ^ n := by
      simp [err,target,hy,abs_of_pos (pow_pos h n)]
    linarith only [hr',hc,he,herr,
      pow_le_pow_of_le_one h.le (a_le hn0 hf y) (show n ≤ n+2 by omega)]

theorem overlap_bound (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) (hP : Body P)
    (hl : lo n ≤ b) (hu : b ≤ hi n) :
    Z f - (∫ x, common f P b x) ≤ 103683 * E₀ f P b + Z f * Δ f := by
  have hn0 : 0 < n := by omega
  have hb := (lo_pos hn).trans_le hl
  obtain ⟨hi,he⟩ := overlap_change hn0 hf hP hb
  have hE := (section_variation hn0 hf hP hb).1
  have hR := R_integrable hn0 hf
  have h := integral_mono_ae (height_integrable hn0 hf)
    ((hi.add (hE.const_mul 3)).add hR) (overlap_point hn hf hP hb)
  simp only [Pi.add_apply] at h
  erw [height_mass hn0 hf,integral_add (hi.add (hE.const_mul _)) hR,
    integral_add hi (hE.const_mul _),integral_const_mul,he] at h
  have hE0 : 0 ≤ E₀ f P b := integral_nonneg fun _ => abs_nonneg _
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hR' := radial_error hn hf hs hP hl hu
  have hle := div_le_self (show 0 ≤ 103680 * E₀ f P b by positivity) hn'
  unfold E₀ at *
  linarith only [h,hR',hle]

end Product
end CubeLocal
