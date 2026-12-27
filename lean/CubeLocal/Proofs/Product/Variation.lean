-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Height

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n} {b C : ℝ} {P : Set (Space n)}

def slice (S : Set (Double n)) (y : Space n) := {z | pair y z ∈ S}
def band (n : ℕ) (r : ℝ) := {z : Space n | ‖z‖ ≤ r}
def target (P : Set (Space n)) (b : ℝ) := P.indicator (fun _ => b)
def err (f : Density n) (P : Set (Space n)) (b : ℝ) (y : Space n) :=
  |a f y ^ n - target P (b^n) y|
def E₀ (f : Density n) (P : Set (Space n)) (b : ℝ) := ∫ y, err f P b y

theorem vol_slices {S : Set (Double n)} (hm : MeasurableSet S) (hi : volume S ≠ ⊤) :
    Integrable (fun y => vol (slice S y)) ∧ vol S = ∫ y, vol (slice S y) := by
  let g := fun u : Space n × Space n => S.indicator (fun _ => (1:ℝ)) (pair u.1 u.2)
  have h : Integrable (S.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hi)
  have hgi : Integrable g (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa [g,Function.comp_def] using (preserve n).integrable_comp_of_integrable h
  have he (y : Space n) : (∫ z, g (y,z)) = vol (slice S y) := by
    have hsl : MeasurableSet (slice S y) := hm.preimage
      (continuous_pair.comp (by fun_prop : Continuous (fun z : Space n => (y,z)))).measurable
    have hpoint (z : Space n) : g (y,z) = (slice S y).indicator (fun _ => (1:ℝ)) z := by
      by_cases hz : pair y z ∈ S <;> simp [g,slice,hz]
    simp only [hpoint,integral_indicator_const _ hsl,smul_eq_mul,mul_one,vol]
  constructor
  · simpa only [he] using hgi.integral_prod_left
  · have hn := integral_pair (S.indicator (fun _ => (1:ℝ)))
    rw [integral_indicator_const _ hm,smul_eq_mul,mul_one,Measure.volume_eq_prod] at hn
    exact hn.trans ((integral_prod g hgi).trans (integral_congr_ae (Eventually.of_forall he)))

theorem band_eq {r : ℝ} (hr : 0 ≤ r) : band n r = dilate r (cube n) := by
  rcases hr.eq_or_lt with rfl|hr
  · ext z
    exact ⟨fun hz => ⟨0,zero_cube n,by simp [norm_le_zero_iff.mp hz]⟩,
      by rintro ⟨x,_,rfl⟩; simp [band]⟩
  exact Set.ext fun z => (dilate_cube_iff hr z).symm

theorem band_vol {r : ℝ} (hr : 0 ≤ r) : vol (band n r) = r^n * vol (cube n) := by
  rw [band_eq hr,vol_scaled hr]

theorem band_symm {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    vol (band n r ∆ band n t) = |r^n-t^n| * vol (cube n) := by
  wlog h : t ≤ r generalizing r t
  · rw [symmDiff_comm,abs_sub_comm]
    exact this ht hr (le_of_not_ge h)
  have hi : band n t ⊆ band n r := fun _ hx => le_trans hx h
  have hc (u : ℝ) (hu : 0 ≤ u) : IsCompact (band n u) := by
    rw [band_eq hu];exact scaled_compact _ _
  rw [Set.symmDiff_def,sdiff_eq_empty.mpr hi,union_empty,
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht h n)),sub_mul,
    ← band_vol hr, ← band_vol ht]
  exact measureReal_sdiff hi (hc t ht).measurableSet (hc r hr).measure_lt_top.ne

theorem slice_Y (hn : 0 < n) (hf : EvenLaw f) (y : Space n) :
    slice (L (Y f)) y =ᵐ[volume] band n (a f y) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  filter_upwards [volume.ae_ne (0:Space n)] with z hz
  exact section_norm hn hf y hz

theorem slice_box (hn : 0 < n) (P : Set (Space n)) (b : ℝ) (y : Space n) :
    slice (box P b) y =ᵐ[volume] band n (target P b y) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  filter_upwards [volume.ae_ne (0:Space n)] with z hz
  change (pair y z ∈ box P b) ↔ (‖z‖ ≤ target P b y)
  by_cases hy : y ∈ P <;> simp [box,target,hy,hz]

theorem a_mass (hn : 0 < n) (hf : EvenLaw f) :
    Integrable (fun y => a f y ^ n) ∧ (∫ y, a f y ^ n) = B f := by
  have hK := (body (by omega : 0 < n+n) (Y_law hf)).compact
  obtain ⟨hi,he⟩ := vol_slices hK.measurableSet hK.measure_lt_top.ne
  have hsl (y : Space n) : vol (slice (L (Y f)) y) = a f y ^ n * vol (cube n) :=
    (measureReal_congr (slice_Y hn hf y)).trans (band_vol (a_nonneg hn hf y))
  simp_rw [hsl] at hi he
  have hv := (cube_body n).vol_pos
  rw [integral_mul_const] at he
  refine ⟨?_,by rw [B,he,mul_div_cancel_right₀ _ hv.ne']⟩
  simpa only [mul_div_cancel_right₀ _ hv.ne'] using hi.div_const (vol (cube n))

theorem section_variation (hn : 0 < n) (hf : EvenLaw f) (hP : Body P) (hb : 0 < b) :
    Integrable (err f P b) ∧
    vol (L (Y f) ∆ box P b) = E₀ f P b * vol (cube n) := by
  have hK := (body (by omega : 0 < n+n) (Y_law hf)).compact
  have hT : IsCompact (box P b) := by
    have he : box P b = (fun u => pair u.1 u.2) '' (P ×ˢ band n b) := by
      apply Set.Subset.antisymm
      · exact fun v hv => ⟨(left v,right v),hv,pair_left_right v⟩
      · rintro _ ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
        exact ⟨by simpa using hy, by simpa using (show ‖z‖ ≤ b from hz)⟩
    rw [he, band_eq hb.le]
    exact (hP.compact.prod (scaled_compact b n)).image continuous_pair
  obtain ⟨hi,he⟩ := vol_slices (hK.measurableSet.symmDiff hT.measurableSet)
    ((measure_mono symmDiff_subset_union).trans_lt (hK.union hT).measure_lt_top).ne
  have hsl (y : Space n) : vol (slice (L (Y f) ∆ box P b) y) = err f P b y * vol (cube n) := by
    have ht : 0 ≤ target P b y := indicator_nonneg (fun _ _ => hb.le) _
    have hh := (measureReal_congr (ae_eq_set_symmDiff (slice_Y hn hf y)
      (slice_box hn P b y))).trans (band_symm (a_nonneg hn hf y) ht)
    have hpow : target P b y ^ n = target P (b^n) y := by
      by_cases hy : y ∈ P <;> simp [target,hy,zero_pow hn.ne']
    rw [hpow] at hh
    exact hh
  simp_rw [hsl] at hi he
  rw [integral_mul_const] at he
  refine ⟨?_,he⟩
  simpa only [mul_div_cancel_right₀ _ (cube_body n).vol_pos.ne'] using hi.div_const (vol (cube n))

theorem approximation (hc : 0 < C) (fit : Fitted C) (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) :
    ∃ U : Frame n, ∃ b : ℝ, lo n ≤ b ∧ b ≤ hi n ∧ 0 ≤ gap (unif (L (Y f))) ∧
      E₀ f (U '' cube n) b ≤ 4 * C * gap (unif (L (Y f))) * Z f := by
  obtain ⟨U,b,hl,hu,hg,hv⟩ := fitted_box hc fit hn hf hs
  rw [(section_variation (by omega) hf (frame_cube U) ((lo_pos hn).trans_le hl)).2] at hv
  exact ⟨U,b,hl,hu,hg,(mul_le_mul_iff_left₀ (cube_body n).vol_pos).mp hv⟩

end Product
end CubeLocal
