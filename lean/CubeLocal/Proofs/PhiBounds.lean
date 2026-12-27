-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

private lemma phi_zero (n : ℕ) : phi n 0 = 0 := by
  simp [phi]

private lemma phi_two_pos {v : ℝ} (hv : 0 < v) :
    phi 2 v = v ^ 2 * Real.log (Real.exp 1 + 1 / v) := by
  rw [phi, if_neg hv.ne', if_pos rfl]

private lemma phi_eq_rpow {n : ℕ} (hn2 : n ≠ 2) (v : ℝ) :
    phi n v = v ^ (1 + 2 / (n : ℝ)) := by
  by_cases hv : v = 0
  · subst hv
    rw [phi, if_pos rfl]
    have hpos : (0 : ℝ) < 1 + 2 / (n : ℝ) := by positivity
    exact (Real.zero_rpow hpos.ne').symm
  · rw [phi, if_neg hv, if_neg hn2]

private lemma log_exp_add_one_div_ge_one {v : ℝ} (hv : 0 < v) :
    1 ≤ Real.log (Real.exp 1 + 1 / v) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + 1 / v) :=
      Real.log_le_log (Real.exp_pos 1) (by linarith [div_pos zero_lt_one hv])

private lemma phi_nonneg (n : ℕ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ phi n v := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp [phi]
  · by_cases hn2 : n = 2
    · subst hn2
      rw [phi_two_pos hv_pos]
      exact mul_nonneg (sq_nonneg v) (le_trans zero_le_one (log_exp_add_one_div_ge_one hv_pos))
    · rw [phi_eq_rpow hn2]
      exact Real.rpow_nonneg hv_pos.le _

private lemma continuousAt_log_comp {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt f a) (hfa : f a ≠ 0) :
    ContinuousAt (fun v => Real.log (f v)) a :=
  (Real.continuousAt_log hfa).comp hf

theorem phi_continuous_nonneg (n : ℕ) (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousWithinAt (phi n) (Ici 0) x := by
  by_cases hn2 : n = 2
  · subst hn2
    rcases hx.eq_or_lt with rfl | hx_pos
    · have hle1 : (fun v : ℝ => -v) ≤ᶠ[𝓝[Ici 0] 0] fun v => v ^ 2 * Real.log v := by
        filter_upwards [self_mem_nhdsWithin] with v hv0
        have hv0' : 0 ≤ v := hv0
        rcases hv0'.eq_or_lt with rfl | hv_pos
        · simp
        · have hlog : Real.log v⁻¹ ≤ v⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hv_pos)
          rw [Real.log_inv] at hlog
          have hneg : -Real.log v ≤ v⁻¹ := by linarith
          have hmul : v ^ 2 * (-Real.log v) ≤ v ^ 2 * v⁻¹ :=
            mul_le_mul_of_nonneg_left hneg (sq_nonneg v)
          have hsq_inv : v ^ 2 * v⁻¹ = v := by
            rw [sq, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]
          rw [mul_neg, hsq_inv] at hmul
          linarith
      have hle2 : (fun v : ℝ => v ^ 2 * Real.log v) ≤ᶠ[𝓝[Ici 0] 0] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with v hv0 hv1
        have hv0' : 0 ≤ v := hv0
        have hv1' : v ≤ 1 := le_of_lt hv1
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v) (Real.log_nonpos hv0' hv1')
      have hneg_tendsto : Tendsto (fun v : ℝ => -v) (𝓝[Ici 0] 0) (𝓝 0) := by
        have h : Tendsto (fun v : ℝ => -v) (𝓝 (0 : ℝ)) (𝓝 (-0)) := continuous_neg.tendsto 0
        rw [neg_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hsq_log : Tendsto (fun v : ℝ => v ^ 2 * Real.log v) (𝓝[Ici 0] 0) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_tendsto tendsto_const_nhds hle1 hle2
      have hterm1 : Tendsto (fun v : ℝ => v ^ 2 * Real.log (1 + Real.exp 1 * v))
          (𝓝[Ici 0] 0) (𝓝 0) := by
        have hinner : ContinuousAt (fun v : ℝ => 1 + Real.exp 1 * v) 0 :=
          continuousAt_const.add (continuousAt_const.mul continuousAt_id)
        have hne : (1 : ℝ) + Real.exp 1 * 0 ≠ 0 := by simp
        have hlog : ContinuousAt (fun v : ℝ => Real.log (1 + Real.exp 1 * v)) 0 :=
          continuousAt_log_comp hinner hne
        have hc : ContinuousAt (fun v : ℝ => v ^ 2 * Real.log (1 + Real.exp 1 * v)) 0 :=
          (continuous_pow 2).continuousAt.mul hlog
        have ht : Tendsto (fun v : ℝ => v ^ 2 * Real.log (1 + Real.exp 1 * v))
            (𝓝[Ici 0] 0) (𝓝 (0 ^ 2 * Real.log (1 + Real.exp 1 * 0))) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht
      have hsub : Tendsto (fun v : ℝ => v ^ 2 * Real.log (1 + Real.exp 1 * v) - v ^ 2 * Real.log v)
          (𝓝[Ici 0] 0) (𝓝 0) := by
        simpa using hterm1.sub hsq_log
      have heq : (fun v : ℝ => v ^ 2 * Real.log (1 + Real.exp 1 * v) - v ^ 2 * Real.log v)
          =ᶠ[𝓝[Ici 0] 0] phi 2 := by
        filter_upwards [self_mem_nhdsWithin] with v hv0
        have hv0' : 0 ≤ v := hv0
        rcases hv0'.eq_or_lt with rfl | hv_pos
        · simp [phi]
        · rw [phi_two_pos hv_pos]
          have hdiv : Real.exp 1 + 1 / v = (1 + Real.exp 1 * v) / v := by
            rw [eq_div_iff hv_pos.ne', add_mul, one_div_mul_cancel hv_pos.ne']
            ring
          have hnum : 1 + Real.exp 1 * v ≠ 0 := by positivity
          rw [hdiv, Real.log_div hnum hv_pos.ne', mul_sub]
      unfold ContinuousWithinAt
      rw [phi_zero]
      exact (tendsto_congr' heq).mp hsub
    · have hev : phi 2 =ᶠ[𝓝 x] fun v => v ^ 2 * Real.log (Real.exp 1 + 1 / v) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with v hv
        exact phi_two_pos hv
      have hinv : ContinuousAt (fun v : ℝ => 1 / v) x :=
        continuousAt_const.div continuousAt_id hx_pos.ne'
      have hadd : ContinuousAt (fun v : ℝ => Real.exp 1 + 1 / v) x :=
        continuousAt_const.add hinv
      have hne : Real.exp 1 + 1 / x ≠ 0 := by positivity
      have hlog : ContinuousAt (fun v : ℝ => Real.log (Real.exp 1 + 1 / v)) x :=
        continuousAt_log_comp hadd hne
      have hg : ContinuousAt (fun v : ℝ => v ^ 2 * Real.log (Real.exp 1 + 1 / v)) x :=
        (continuous_pow 2).continuousAt.mul hlog
      exact ((continuousAt_congr hev).mpr hg).continuousWithinAt
  · have hfun : phi n = fun v : ℝ => v ^ (1 + 2 / (n : ℝ)) := funext (phi_eq_rpow hn2)
    rw [hfun]
    have hexp : (0 : ℝ) ≤ 1 + 2 / (n : ℝ) := by positivity
    have hc : Continuous (fun v : ℝ => v ^ (1 + 2 / (n : ℝ))) :=
      continuous_id.rpow_const (fun _ => Or.inr hexp)
    exact hc.continuousAt.continuousWithinAt

theorem phi_mono (n : ℕ) (hn : 2 ≤ n) : MonotoneOn (phi n) (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  by_cases hn2 : n = 2
  · subst hn2
    rcases hx0.eq_or_lt with rfl | hx_pos
    · rw [phi_zero]
      exact phi_nonneg 2 hy0
    · have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
      rw [phi_two_pos hx_pos, phi_two_pos hy_pos]
      set L : ℝ := Real.log (Real.exp 1 + 1 / y)
      have hL : 1 ≤ L := log_exp_add_one_div_ge_one hy_pos
      have hdiv : y / x * (1 / y) = 1 / x := by
        rw [eq_div_iff hx_pos.ne']
        calc y / x * (1 / y) * x = 1 / y * (y / x * x) := by ring
          _ = 1 / y * y := by rw [div_mul_cancel₀ y hx_pos.ne']
          _ = 1 := one_div_mul_cancel hy_pos.ne'
      have h1yx : 1 ≤ y / x := (one_le_div hx_pos).mpr hxy
      have hexp_le : Real.exp 1 ≤ y / x * Real.exp 1 :=
        le_mul_of_one_le_left (Real.exp_pos 1).le h1yx
      have harg_le : Real.exp 1 + 1 / x ≤ y / x * (Real.exp 1 + 1 / y) := by
        rw [mul_add, hdiv]
        linarith
      have hpos_x : 0 < Real.exp 1 + 1 / x := by positivity
      have hyx_ne : y / x ≠ 0 := (div_pos hy_pos hx_pos).ne'
      have harg_y_ne : Real.exp 1 + 1 / y ≠ 0 := by positivity
      have hlog_mul : Real.log (Real.exp 1 + 1 / x) ≤ Real.log (y / x) + L := by
        calc Real.log (Real.exp 1 + 1 / x)
            ≤ Real.log (y / x * (Real.exp 1 + 1 / y)) := Real.log_le_log hpos_x harg_le
          _ = Real.log (y / x) + L := Real.log_mul hyx_ne harg_y_ne
      have hlog_yx : Real.log (y / x) ≤ y / x - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
      have hlog : Real.log (Real.exp 1 + 1 / x) ≤ L + (y / x - 1) := by linarith
      have hsq : x ^ 2 * (y / x - 1) = x * y - x ^ 2 := by
        calc x ^ 2 * (y / x - 1) = x * (y / x * x) - x ^ 2 := by ring
          _ = x * y - x ^ 2 := by rw [div_mul_cancel₀ y hx_pos.ne']
      have hstep1 : x ^ 2 * Real.log (Real.exp 1 + 1 / x) ≤ x ^ 2 * L + (x * y - x ^ 2) := by
        calc x ^ 2 * Real.log (Real.exp 1 + 1 / x)
            ≤ x ^ 2 * (L + (y / x - 1)) := mul_le_mul_of_nonneg_left hlog (sq_nonneg x)
          _ = x ^ 2 * L + x ^ 2 * (y / x - 1) := mul_add _ _ _
          _ = x ^ 2 * L + (x * y - x ^ 2) := by rw [hsq]
      have hstep2 : x * y - x ^ 2 ≤ (y ^ 2 - x ^ 2) * L := by
        have hxy_sq : x * y ≤ y ^ 2 := by nlinarith
        have hdiff_nonneg : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith
        have hdiff_L : y ^ 2 - x ^ 2 ≤ (y ^ 2 - x ^ 2) * L :=
          le_mul_of_one_le_right hdiff_nonneg hL
        linarith
      calc x ^ 2 * Real.log (Real.exp 1 + 1 / x)
          ≤ x ^ 2 * L + (x * y - x ^ 2) := hstep1
        _ ≤ x ^ 2 * L + (y ^ 2 - x ^ 2) * L := by linarith
        _ = y ^ 2 * L := by ring
  · rw [phi_eq_rpow hn2, phi_eq_rpow hn2]
    have hexp : (0 : ℝ) ≤ 1 + 2 / (n : ℝ) := by positivity
    exact Real.rpow_le_rpow hx0 hxy hexp

theorem phi_scale (n : ℕ) (hn : 2 ≤ n) {a v : ℝ} (ha : 1 ≤ a) (hv : 0 ≤ v) :
    phi n (a*v) ≤ a^2 * phi n v := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp [phi]
  · have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hav_pos : 0 < a * v := mul_pos ha_pos hv_pos
    by_cases hn2 : n = 2
    · subst hn2
      rw [phi_two_pos hav_pos, phi_two_pos hv_pos]
      have hle_div : 1 / (a * v) ≤ 1 / v :=
        one_div_le_one_div_of_le hv_pos (le_mul_of_one_le_left hv_pos.le ha)
      have hlog : Real.log (Real.exp 1 + 1 / (a * v)) ≤ Real.log (Real.exp 1 + 1 / v) :=
        Real.log_le_log (by positivity) (by linarith)
      calc (a * v) ^ 2 * Real.log (Real.exp 1 + 1 / (a * v))
          ≤ (a * v) ^ 2 * Real.log (Real.exp 1 + 1 / v) :=
            mul_le_mul_of_nonneg_left hlog (sq_nonneg (a * v))
        _ = a ^ 2 * (v ^ 2 * Real.log (Real.exp 1 + 1 / v)) := by ring
    · rw [phi_eq_rpow hn2, phi_eq_rpow hn2, Real.mul_rpow ha_pos.le hv_pos.le]
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_two hn_real
      have hdiv_le : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_real
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      have hexp_le : 1 + 2 / (n : ℝ) ≤ ((2 : ℕ) : ℝ) := by linarith
      have hpow : a ^ (1 + 2 / (n : ℝ)) ≤ a ^ (2 : ℕ) := by
        calc a ^ (1 + 2 / (n : ℝ))
            ≤ a ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le ha hexp_le
          _ = a ^ (2 : ℕ) := Real.rpow_natCast a 2
      exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hv_pos.le _)

end CubeLocal
