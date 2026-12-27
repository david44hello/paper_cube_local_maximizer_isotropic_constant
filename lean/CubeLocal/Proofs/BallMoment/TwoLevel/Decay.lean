-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.TwoLevel.Levels

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n} {x : Space n} {s h : ℝ}

/-- The common inner radius used on every normalized ray. -/
def b (h : ℝ) : ℝ := (1 + h)⁻¹

namespace TwoLevelData

variable (D : TwoLevelData f s h)
include D

theorem n_pos : 0 < n := by linarith [D.dim]
theorem p_ge : 4 ≤ (n : ℝ) + 2 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast D.dim
  linarith

theorem hp_small : h * ((n : ℝ) + 2) ≤ 1 / 32 := by
  linarith [(le_div_iff₀ (by positivity : 0 < 32 * ((n : ℝ) + 2))).mp D.h_le]

theorem sp_small : s * ((n : ℝ) + 2) ≤ 1 / 16 := by
  linarith [(le_div_iff₀ (by positivity : 0 < 16 * ((n : ℝ) + 2))).mp D.s_le]

theorem h_small : h ≤ 1 / 32 := by
  nlinarith [D.hp_small, D.p_ge, D.h_pos]

theorem s_small : s ≤ 1 / 16 := by
  nlinarith [D.sp_small, D.p_ge, D.s_pos]

theorem b_pos : 0 < b h := inv_pos.mpr (by linarith [D.h_pos])
theorem b_lt : b h < 1 := inv_lt_one_of_one_lt₀ (by linarith [D.h_pos])

theorem b_mul : b h * (1 + h) = 1 := inv_mul_cancel₀ (by linarith [D.h_pos])

theorem b_gap : 1 - b h ≤ h := by nlinarith [D.b_mul, D.b_lt, D.h_pos]

theorem b_half : 1 / 2 ≤ b h := by linarith [D.b_gap, D.h_small]

theorem band : ((n : ℝ) + 2) * (1 - b h ^ 2) ≤ 1 / 16 := by
  have hle : 1 - b h ^ 2 ≤ 2 * h := by nlinarith [sq_nonneg (1 - b h), D.b_gap]
  linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (n : ℝ) + 2), D.hp_small]

theorem inner_mem (hx : UnitRay f x) : b h • x ∈ level f s := by
  obtain ⟨z, hz, hzx⟩ := D.fit (hx.mem D.law)
  rw [← hzx, smul_smul, D.b_mul, one_smul]
  exact hz

theorem V_b (hx : UnitRay f x) : V f (b h • x) ≤ s :=
  ((level_iff_V D.law).mp (D.inner_mem hx)).2

theorem V_small (hx : UnitRay f x) {r : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b h) :
    V f (r • x) ≤ s := by
  have h0 : (0 : Space n) ∈ level f s := mem_of_mem_nhds (level_nhds D.law D.s_pos)
  have h := (level_body D.law D.s_pos).convex h0 (D.inner_mem hx)
    (sub_nonneg.mpr ((div_le_one D.b_pos).mpr hrb)) (div_nonneg hr D.b_pos.le)
    (sub_add_cancel 1 _)
  rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ D.b_pos.ne'] at h
  exact ((level_iff_V D.law).mp h).2

theorem V_ratio (hx : UnitRay f x) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 1) :
    V f (r • x) / r ≤ V f (t • x) / t := by
  have hf := D.law
  have h0 : (0 : ℝ) • x ∈ Function.support f := by
    rw [zero_smul]; exact (peak_pos hf).ne'
  have hr' : r • x ∈ Function.support f :=
    ((level_iff_V hf).mp ((hx.level_iff hf hr.le).mpr (hrt.trans ht))).1.ne'
  have ht' : t • x ∈ Function.support f :=
    ((level_iff_V hf).mp ((hx.level_iff hf (hr.le.trans hrt)).mpr ht)).1.ne'
  simpa only [zero_smul, V_zero hf, sub_zero] using
    (V_ray_convex hf x).secant_mono (a := 0) (x := r) (y := t)
      h0 hr' ht' hr.ne' (hr.trans_le hrt).ne' hrt

/-- Slopes beyond 1 dominate the slope from b to 1, even when the support
terminates at a finite radius. The positive endpoint hypothesis keeps both
potentials in the domain of convexity. -/
theorem V_growth (hx : UnitRay f x) {r t q : ℝ} (hr : 1 ≤ r) (hrt : r < t)
    (ht : 0 < f (t • x)) (hq : 0 ≤ q) (hqh : q * h ≤ 1 - s) :
    q * (t - r) ≤ V f (t • x) - V f (r • x) := by
  have hf := D.law
  have hb : b h • x ∈ Function.support f :=
    ((level_iff_V hf).mp (D.inner_mem hx)).1.ne'
  have h1 : (1 : ℝ) • x ∈ Function.support f := by
    rw [one_smul]; exact ((level_iff_V hf).mp (hx.mem hf)).1.ne'
  have hr' : r • x ∈ Function.support f := by
    have ht0 := (zero_lt_one.trans_le hr).trans hrt
    have ha := (support_convex hf) (show (0 : Space n) ∈ Function.support f from (peak_pos hf).ne')
      (show t • x ∈ Function.support f from ht.ne')
      (sub_nonneg.mpr ((div_le_one ht0).mpr hrt.le))
      (div_nonneg (zero_le_one.trans hr) ht0.le) (sub_add_cancel 1 _)
    rwa [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ ht0.ne'] at ha
  have hcv := V_ray_convex hf x
  have hbr := D.b_lt.trans_le hr
  have h0 : q ≤ (V f ((1 : ℝ) • x) - V f (b h • x)) / (1 - b h) := by
    rw [le_div_iff₀ (sub_pos.mpr D.b_lt), one_smul]
    exact (mul_le_mul_of_nonneg_left D.b_gap hq).trans (hqh.trans
      (sub_le_sub (hx.V_ge_one hf (hr.trans_lt hrt) ht) (D.V_b hx)))
  have h1' := hcv.secant_mono (a := b h) (x := 1) (y := r) hb h1 hr'
    D.b_lt.ne' hbr.ne' hr
  have h2 := hcv.slope_mono_adjacent (x := b h) (y := r) (z := t) hb ht.ne' hbr hrt
  exact (le_div_iff₀ (sub_pos.mpr hrt)).mp (h0.trans (h1'.trans h2))

/-- Polynomial tail comparison. It holds with two different exponents used
below for the upper inclusion and for the volume estimate. -/
theorem tail_mono (hx : UnitRay f x) {r t q : ℝ} (hr : 1 ≤ r) (hrt : r ≤ t)
    (hq : 0 ≤ q) (hqh : q * h ≤ 1 - s) :
    t ^ q * w f (t • x) ≤ r ^ q * w f (r • x) := by
  rcases hrt.eq_or_lt with rfl | hrt
  · exact le_rfl
  have hf := D.law
  have hr0 := zero_lt_one.trans_le hr
  have ht0 := hr0.trans hrt
  rcases (hf.nonneg (t • x)).eq_or_lt with hz | ht
  · rw [show w f (t • x) = 0 by simp [w, ← hz], mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hr0.le _) (w_nonneg hf _)
  have hwr : 0 < w f (r • x) := by
    have h := w_smul hf (t • x) (div_pos hr0 ht0) ((div_lt_one ht0).mpr hrt)
    rw [smul_smul, div_mul_cancel₀ _ ht0.ne'] at h
    exact (Real.rpow_pos_of_pos (w_pos hf ht) _).trans_le h
  have hl : Real.log t - Real.log r ≤ t - r := by
    rw [← Real.log_div ht0.ne' hr0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ht0 hr0)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hr0]
    nlinarith
  have hv := D.V_growth hx hr hrt ht hq hqh
  unfold V at hv
  rw [← Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos ht0 _) (w_pos hf ht))
      (mul_pos (Real.rpow_pos_of_pos hr0 _) hwr),
    Real.log_mul (Real.rpow_pos_of_pos ht0 _).ne' (w_pos hf ht).ne',
    Real.log_mul (Real.rpow_pos_of_pos hr0 _).ne' hwr.ne',
    Real.log_rpow ht0, Real.log_rpow hr0]
  linarith only [hv, mul_le_mul_of_nonneg_left hl hq]

end TwoLevelData

end BallMoment
end CubeLocal
