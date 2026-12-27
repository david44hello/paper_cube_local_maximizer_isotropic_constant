-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Return.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Return

variable {n : ℕ} {f : Density n} {δ : ℝ}

private theorem contracted (hf : EvenLaw f) (x : Space n) {a c : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hc : 0 ≤ c) (hcx : c ≤ f x) (hc0 : Real.exp 1 * c ≤ f 0) :
    (1 + a) * c ≤ f ((1 - a) • x) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [mul_zero]; exact hf.nonneg _
  have h := hf.concave 0 x (1 - a) (by linarith) (by linarith)
  rw [smul_zero, zero_add, sub_sub_cancel] at h
  refine le_trans ?_ h
  calc
    _ ≤ Real.exp a * c :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp a]) hc.le
    _ = (Real.exp 1 * c) ^ a * c ^ (1 - a) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hc.le, Real.exp_one_rpow, mul_assoc,
        ← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (by positivity) hc0 ha.le)
      (Real.rpow_le_rpow hc.le hcx (by linarith)) (by positivity) (Real.rpow_nonneg (hf.nonneg _) _)

/-- The contraction is applied directly to the overlap min(f,U). -/
theorem Data.peak (D : Data f δ) (x : Space n) : f x ≤ Real.exp 1 * (2 ^ n : ℝ)⁻¹ := by
  have hf := D.hf
  have hu := (cube_body n).evenLaw
  refine (hf.maximum x).trans ?_
  by_contra! h
  let a := 1 / (2 * (n : ℝ))
  let r := 1 - a
  have hn := D.n_ge
  have hn0 := D.n_pos
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr : 0 < r := sub_pos.mpr ha'
  have hr' : r ≤ 1 := sub_le_self _ ha.le
  have hna : (n : ℝ) * a = 1 / 2 := by unfold a; field_simp
  have hpow : 1 / 2 ≤ r ^ n := by
    have hb := one_add_mul_le_pow (by linarith : -(2 : ℝ) ≤ -a) n
    rw [mul_neg, hna, ← sub_eq_add_neg] at hb
    exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1 - 1 / 2) hb
  let u := unif (cube n)
  let plus := fun y => max (f y - u y) 0
  let minus := fun y => max (u y - f y) 0
  have hi : Integrable plus := positive_integrable hf.integrable hu.integrable
  have hj : Integrable minus := positive_integrable hu.integrable hf.integrable
  have hp : (∫ y, plus y) = δ := (tv_pos_part hu.mass hf.mass).trans
    ((tv_symm _ _).trans D.eq)
  have hm : (∫ y, minus y) = δ := (tv_pos_part hf.mass hu.mass).trans D.eq
  have hpt (y : Space n) : a * u y ≤ plus (r • y) + (1 + a) * minus y := by
    have hplus : 0 ≤ plus (r • y) := le_max_right _ _
    have hminus : 0 ≤ minus y := le_max_right _ _
    by_cases hy : y ∈ cube n
    · have hry : r • y ∈ cube n := by
        rw [cube_iff_norm, norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_le_of_le_one_right hr.le ((cube_iff_norm _).mp hy)).trans hr'
      have huy : u y = (2 ^ n : ℝ)⁻¹ := by simp [u, unif, cube_vol, hy]
      have hur : u (r • y) = u y := by simp [u, unif, hy, hry]
      have he := contracted hf y ha ha' (le_min (hu.nonneg y) (hf.nonneg y)) (min_le_right _ _)
        ((mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le).trans (by
          change Real.exp 1 * u y ≤ f 0
          rw [huy]
          exact h.le))
      have h₁ : f (r • y) - u y ≤ plus (r • y) := by
        rw [← hur]; exact le_max_left _ _
      have h₂ : u y - minus y ≤ min (u y) (f y) := le_min (by linarith)
        (by have : u y - f y ≤ minus y := le_max_left _ _; linarith)
      change (1 + a) * min (u y) (f y) ≤ f (r • y) at he
      linarith only [h₁, he, mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1 + a)]
    · have huy : u y = 0 := by simp [u, unif, hy]
      rw [huy, mul_zero]
      positivity
  have hsum := integral_mono (hu.integrable.const_mul a)
    ((hi.comp_smul hr.ne').add (hj.const_mul (1 + a))) hpt
  have hmass : (∫ y, u y) = 1 := hu.mass
  change (∫ y, a * u y) ≤ ∫ y, plus (r • y) + (1 + a) * minus y at hsum
  rw [integral_const_mul, hmass, integral_add (hi.comp_smul hr.ne') (hj.const_mul _),
    Measure.integral_comp_smul, integral_const_mul, hp, hm,
    Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hr _)), smul_eq_mul] at hsum
  have hb : (r ^ n)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (pow_pos hr _)]
    linarith
  have hle : a ≤ 4 * δ := by
    linarith only [hsum, mul_le_mul_of_nonneg_right hb D.pos.le,
      mul_le_mul_of_nonneg_right ha'.le D.pos.le]
  linarith only [mul_le_mul_of_nonneg_left hle hn0.le, hna, D.n_mul]

end Return
end CubeLocal
