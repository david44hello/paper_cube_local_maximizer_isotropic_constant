-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.Ray
public import CubeLocal.Proofs.BallMoment.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n} {x : Space n} {s h : ℝ}

/-- The geometric and numerical hypotheses of Lemma 5.1. -/
structure TwoLevelData (f : Density n) (s h : ℝ) : Prop where
  dim : 2 ≤ n
  law : EvenLaw f
  s_pos : 0 < s
  s_le : s ≤ 1 / (16 * ((n : ℝ) + 2))
  h_pos : 0 < h
  h_le : h ≤ 1 / (32 * ((n : ℝ) + 2))
  fit : level f 1 ⊆ dilate (1 + h) (level f s)

theorem V_zero (hf : EvenLaw f) : V f 0 = 0 := by simp [V, w_zero hf]

theorem V_convex (hf : EvenLaw f) : ConvexOn ℝ (Function.support f) (V f) := by
  refine ⟨support_convex hf, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxp := w_pos hf (lt_of_le_of_ne (hf.nonneg x) (Ne.symm hx))
  have hyp := w_pos hf (lt_of_le_of_ne (hf.nonneg y) (Ne.symm hy))
  have h := (logConcave_ofReal (w_concave hf) (w_nonneg hf)).rpow_mul_rpow_le
    (x := x) (y := y) ha hb hab
  rw [ENNReal.ofReal_rpow_of_nonneg hxp.le ha, ENNReal.ofReal_rpow_of_nonneg hyp.le hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hxp.le _),
    ENNReal.ofReal_le_ofReal_iff (w_nonneg hf _)] at h
  have hl := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hxp a) (Real.rpow_pos_of_pos hyp b)) h
  rw [Real.log_mul (Real.rpow_pos_of_pos hxp a).ne' (Real.rpow_pos_of_pos hyp b).ne',
    Real.log_rpow hxp, Real.log_rpow hyp] at hl
  simpa only [V, smul_eq_mul, mul_neg, ← neg_add] using neg_le_neg hl

theorem V_ray_convex (hf : EvenLaw f) (x : Space n) :
    ConvexOn ℝ {r : ℝ | r • x ∈ Function.support f} (fun r : ℝ => V f (r • x)) :=
  (V_convex hf).comp_linearMap (LinearMap.toSpanSingleton ℝ _ x)

theorem support_zero_interior (hf : EvenLaw f) : 0 ∈ interior (Function.support f) := by
  obtain ⟨y, hy⟩ := support_interior hf
  have hy' : -y ∈ Function.support f := by
    simpa only [Function.mem_support, hf.even] using
      (show y ∈ Function.support f from interior_subset hy)
  simpa using (support_convex hf).combo_interior_closure_mem_interior hy (subset_closure hy')
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

theorem level_iff_w (hf : EvenLaw f) {u : ℝ} :
    x ∈ level f u ↔ Real.exp (-u) ≤ w f x :=
  (le_div_iff₀ (peak_pos hf)).symm

theorem level_iff_V (hf : EvenLaw f) {u : ℝ} :
    x ∈ level f u ↔ 0 < f x ∧ V f x ≤ u := by
  rw [level_iff_w hf]
  have aux (hx : 0 < f x) : Real.exp (-u) ≤ w f x ↔ V f x ≤ u := by
    rw [← exp_neg_V hf hx, Real.exp_le_exp, neg_le_neg_iff]
  exact ⟨fun h => by
      have hx : 0 < f x := by
        simpa using (lt_div_iff₀ (peak_pos hf)).mp ((Real.exp_pos _).trans_le h : 0 < f x / f 0)
      exact ⟨hx, (aux hx).mp h⟩,
    fun h => (aux h.1).mpr h.2⟩

theorem interior_level_of_lt (hf : EvenLaw f) (hx : x ∈ interior (Function.support f))
    {u : ℝ} (hu : V f x < u) : x ∈ interior (level f u) := by
  have hc := (V_convex hf).continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [mem_interior_iff_mem_nhds.mp hx, hc (Iio_mem_nhds hu)] with y hy hy'
  exact (level_iff_V hf).mpr ⟨lt_of_le_of_ne (hf.nonneg _) (Ne.symm hy), (mem_Iio.mp hy').le⟩

theorem level_nhds (hf : EvenLaw f) {u : ℝ} (hu : 0 < u) : level f u ∈ 𝓝 0 :=
  mem_interior_iff_mem_nhds.mp (interior_level_of_lt hf (support_zero_interior hf)
    (by rwa [V_zero hf]))

theorem level_body (hf : EvenLaw f) {u : ℝ} (hu : 0 < u) : Body (level f u) where
  compact := Metric.isCompact_iff_isClosed_bounded.mpr ⟨closed_superlevel hf _,
    bounded_superlevel hf (mul_pos (Real.exp_pos _) (peak_pos hf))⟩
  convex := convex_superlevel hf _
  interiorNonempty := ⟨0, mem_interior_iff_mem_nhds.mpr (level_nhds hf hu)⟩
  symm := fun x hx => by simpa only [level, mem_ofPred_eq, hf.even] using hx

/-- Unit of length along a ray is chosen at the boundary of the unit level. -/
def UnitRay (f : Density n) (x : Space n) : Prop := gauge (level f 1) x = 1

theorem unitRay_exists (hf : EvenLaw f) (hx : x ≠ 0) :
    ∃ (a : ℝ) (y : Space n), 0 < a ∧ UnitRay f y ∧ x = a • y := by
  let a := gauge (level f 1) x
  have ha : 0 < a := (gauge_pos (absorbent_nhds_zero (level_nhds hf zero_lt_one))
    ((NormedSpace.isVonNBounded_iff ℝ).mpr (level_body hf zero_lt_one).compact.isBounded)).mpr hx
  refine ⟨a, a⁻¹ • x, ha, ?_, (smul_inv_smul₀ ha.ne' x).symm⟩
  rw [UnitRay, gauge_smul_of_nonneg (inv_pos.mpr ha).le, smul_eq_mul]
  exact inv_mul_cancel₀ ha.ne'

theorem UnitRay.ne_zero (hx : UnitRay f x) : x ≠ 0 := by
  intro h
  simp [UnitRay, h] at hx

theorem UnitRay.level_iff (hx : UnitRay f x) (hf : EvenLaw f)
    {r : ℝ} (hr : 0 ≤ r) : r • x ∈ level f 1 ↔ r ≤ 1 := by
  have h := gauge_le_one_iff_mem_closure (x := r • x)
    (level_body hf zero_lt_one).convex (level_nhds hf zero_lt_one)
  rw [(level_body hf zero_lt_one).compact.isClosed.closure_eq, gauge_smul_of_nonneg hr,
    smul_eq_mul, show gauge (level f 1) x = 1 from hx, mul_one] at h
  exact h.symm

theorem UnitRay.mem (hx : UnitRay f x) (hf : EvenLaw f) : x ∈ level f 1 := by
  simpa using (hx.level_iff hf zero_le_one).mpr le_rfl

theorem UnitRay.V_ge_one (hx : UnitRay f x) (hf : EvenLaw f)
    {t : ℝ} (ht : 1 < t) (hpos : 0 < f (t • x)) : 1 ≤ V f x := by
  have ht0 := zero_lt_one.trans ht
  have hi := (support_convex hf).combo_interior_closure_mem_interior (support_zero_interior hf)
    (subset_closure (show t • x ∈ Function.support f from hpos.ne'))
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)) (inv_pos.mpr ht0).le (sub_add_cancel 1 _)
  rw [smul_zero, zero_add, inv_smul_smul₀ ht0.ne'] at hi
  by_contra! h
  have hg := (gauge_lt_one_iff_mem_interior (level_body hf zero_lt_one).convex
    (level_nhds hf zero_lt_one)).mpr (interior_level_of_lt hf hi h)
  exact hg.ne hx

end BallMoment
end CubeLocal
