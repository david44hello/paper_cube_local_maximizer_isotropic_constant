-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Block

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n} {C b : ℝ}

def box (P : Set (Space n)) (b : ℝ) : Set (Double n) :=
  {v | left v ∈ P ∧ ‖right v‖ ≤ b}

theorem vol_scaled {r : ℝ} (hr : 0 ≤ r) (S : Set (Space n)) :
    vol (dilate r S) = r^n * vol S := by
  open scoped Pointwise in
    change volume.real (r • S) = _
  rw [Measure.real, Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    show Module.finrank ℝ (Space n) = n by simp [Space], abs_of_nonneg (pow_nonneg hr _)]
  rfl

theorem scaled_compact (r : ℝ) (n : ℕ) : IsCompact (dilate r (cube n)) :=
  (cube_body _).compact.image (by fun_prop)

theorem cube_le_Z (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) :
    vol (cube n) ≤ 2 * Z f := by
  obtain ⟨hr,hr',_,he,_⟩ := numeric hn
  have hl : lo n ≤ (1 + eta n)⁻¹ := by
    have hp : 0 < 1 + eta n := by unfold eta; positivity
    rw [← one_div, le_div_iff₀ hp]
    unfold lo eta
    nlinarith [sq_nonneg (radius n)]
  let S := dilate (lo n) (cube n)
  have hle (x : Space n) (hx : x ∈ S) : 9/10 ≤ w f x := by
    have hh := hs.1 (cube_mono (lo_pos hn) hl hx)
    apply le_trans _ ((le_div_iff₀ (peak_pos hf)).mpr hh : Real.exp (-smallLevel n) ≤ w f x)
    linarith [Real.add_one_le_exp (-smallLevel n)]
  have h := setIntegral_mono_on (integrableOn_const (scaled_compact (lo n) n).measure_lt_top.ne)
    (w_integrable hf).integrableOn (scaled_compact (lo n) n).measurableSet hle
  have hi := setIntegral_le_integral (s := S) (w_integrable hf)
    (Eventually.of_forall (w_nonneg hf))
  rw [setIntegral_const, smul_eq_mul] at h
  rw [w_mass hf] at hi
  change vol (dilate (lo n) (cube n)) * (9/10) ≤ _ at h
  rw [vol_scaled (lo_pos hn).le] at h
  nlinarith [mul_le_mul_of_nonneg_right (small_powers hn (by omega : n ≤ 2*n+2)).1
    (cube_body n).vol_pos.le, (cube_body n).vol_pos]

theorem restored_bounds (hn : 2 ≤ n) {d : ℝ} (hd : |d-1| ≤ 32*radius (n+n)) :
    lo n ≤ outer n*d ∧ outer n*d ≤ hi n := by
  obtain ⟨hp,hb,_,_,ht⟩ := numeric hn
  rw [ht] at hd
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  unfold lo hi outer eta
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hb hp.le]

theorem box_eq (U : Frame n) (d : ℝ) (hd : 0 < outer n * d)
    (A : Frame (n+n)) (he : ∀ x z, A (pair x z) = pair (U x) (d • z)) :
    scale (outer n) (outer_pos n) '' (A '' cube (n+n)) =
      box ((U.trans (scale (outer n) (outer_pos n))) '' cube n) (outer n*d) := by
  have hp (x z : Space n) : scale (outer n) (outer_pos n) (A (pair x z)) =
      pair (U.trans (scale (outer n) (outer_pos n)) x) ((outer n*d) • z) := by
    rw [he,mul_smul]
    exact (pair_smul (outer n) (U x) (d • z)).symm
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨hx,hz⟩ := (split_cube v).mp hv
    rw [← pair_left_right v, hp]
    simp only [box, mem_ofPred_eq,left_pair,right_pair]
    exact ⟨⟨_,hx,rfl⟩,(dilate_cube_iff hd _).mp ⟨_,hz,rfl⟩⟩
  · intro v hv
    obtain ⟨⟨x,hx,he'⟩,hz⟩ := hv
    obtain ⟨z,hz',he''⟩ := (dilate_cube_iff hd _).mpr hz
    exact ⟨_,⟨pair x z, (pair_cube x z).mpr ⟨hx,hz'⟩, rfl⟩,
      (hp _ _).trans (ext_pair (by rw [left_pair,he']) (by rw [right_pair];exact he''))⟩

theorem restored_subset (hn : 2 ≤ n) {A : Frame (n+n)} (hc : closeFrame (radius (n+n)) A) :
    scale (outer n) (outer_pos n) '' (A '' cube (n+n)) ⊆ dilate (hi n) (cube (n+n)) := by
  have hp : 0 < hi n := by unfold hi radius; positivity
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  apply (dilate_cube_iff hp _).mpr
  change ‖outer n • A v‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (outer_pos n).le]
  have hv' : ‖A v‖ ≤ 1 + 32*radius (n+n) := by
    have := norm_sub_norm_le (A v) v
    linarith [hc v hv,(cube_norm v).mp hv]
  exact (mul_le_mul_of_nonneg_left hv' (outer_pos n).le).trans
    (restored_bounds hn (by rw [add_sub_cancel_left,abs_of_nonneg (by unfold radius; positivity)])).2

/-- Restoring the scale in Proposition 2.1, including a uniform estimate
relative to Z rather than the volume of the approximating box. -/
theorem fitted_box (hc : 0 < C) (fit : Fitted C) (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) :
    ∃ U : Frame n, ∃ b : ℝ, lo n ≤ b ∧ b ≤ hi n ∧ 0 ≤ gap (unif (L (Y f))) ∧
      vol (L (Y f) ∆ box (U '' cube n) b) ≤
        4 * C * gap (unif (L (Y f))) * Z f * vol (cube n) := by
  have ho := outer_pos n
  have hd : 0 < radius (n+n) := by unfold radius; positivity
  obtain ⟨A,ha,he,hdef⟩ := fit (n+n) (by omega) _ (reduced_body hn hf) _ hd le_rfl
    (reduced_sandwich hn hf hs)
  obtain ⟨U,d,he'⟩ := block_decomposition (by omega) he
  let i : Fin n := ⟨0, by omega⟩
  have hdc : |d-1| ≤ 32*radius (n+n) := by
    have hq : (fun _ => (1:ℝ)) ∈ cube n := (mem_cube_iff _).mpr (by simp)
    have hl := (norm_le_pi_norm _ (Fin.natAdd n i)).trans
      (ha _ ((pair_cube _ _).mpr ⟨zero_cube n,hq⟩))
    simpa [he'] using hl
  obtain ⟨hlo,hhi⟩ := restored_bounds hn hdc
  let R : Frame (n+n) := scale (outer n) ho
  have hR : R '' reduced f = L (Y f) := by
    ext v
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      change outer n • ((outer n)⁻¹ • x) ∈ _
      rwa [smul_inv_smul₀ ho.ne']
    · intro hv
      exact ⟨_,⟨v,hv,rfl⟩,smul_inv_smul₀ ho.ne' _⟩
  have hg := RadialGap.gap_image (reduced_body hn hf) R
  rw [hR] at hg
  rw [← hg] at hdef
  have hbox := box_eq U d ((lo_pos hn).trans_le hlo) A he'
  let T := R '' (A '' cube (n+n))
  have hpos : 0 < vol T := ((frame_cube A).frame R).vol_pos
  have hratio := RadialGap.symmDiff_ratio_image R (reduced f) (A '' cube (n+n))
  rw [hR] at hratio
  have hsym : vol (L (Y f) ∆ T) / vol T ≤ C * gap (unif (L (Y f))) :=
    hratio.trans_le hdef
  have hcg := le_trans (div_nonneg (by unfold vol; exact ENNReal.toReal_nonneg) hpos.le) hsym
  have htv : vol T ≤ 4 * Z f * vol (cube n) := by
    have hm : vol T ≤ vol (dilate (hi n) (cube (n+n))) :=
      measureReal_mono (restored_subset hn ha) (scaled_compact _ _).measure_lt_top.ne
    rw [vol_scaled (by unfold hi radius; positivity), cube_vol, pow_add (2:ℝ), ← cube_vol n] at hm
    apply hm.trans
    have hk := (small_powers hn (by omega : n+n ≤ 2*n+2)).2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [cube_le_Z hn hf hs,(cube_body n).vol_pos, Z_pos hf,
        mul_le_mul_of_nonneg_right hk (cube_body n).vol_pos.le]) (cube_body n).vol_pos.le
  refine ⟨U.trans (scale (outer n) ho),outer n*d,hlo,hhi, nonneg_of_mul_nonneg_right hcg hc, ?_⟩
  rw [← hbox]
  apply ((div_le_iff₀ hpos).mp hsym).trans
  convert mul_le_mul_of_nonneg_left htv hcg using 1
  ring

end Product
end CubeLocal
