-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import CubeLocal.Proofs.Return.Caps

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Return

variable {n : ℕ} {f : Density n} {δ : ℝ}

theorem cap_uniform_one (i : Fin n) :
    (law (unif (cube n))).real (cap i 1) = 0 := by
  change (Heat.U n).real _ = _
  have he : cap i 1 ∩ cube n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact (show 1 < x i from hx.1).not_ge (hx.2.2 i)
  rw [Heat.U_eq, Measure.real, smul_apply, Measure.restrict_apply (cap_meas _ _), he]
  simp

theorem Data.cap_uniform_lower (D : Data f δ) (i : Fin n) :
    4 * δ ≤ (law (unif (cube n))).real (cap i (1 - 8 * δ)) := by
  let lo : Space n := fun j => if j = i then 1 - 8 * δ else -1
  let hi : Space n := fun _ => 1
  let B := pi (univ : Set (Fin n)) fun j => Ioc (lo j) (hi j)
  have hlo : lo ≤ hi := by
    intro j
    unfold lo hi
    split_ifs <;> linarith [D.pos]
  have hs : B ⊆ cap i (1 - 8 * δ) ∩ cube n := by
    intro x hx
    have h : ∀ j, x j ∈ Ioc (lo j) (hi j) := fun j => hx j (mem_univ j)
    refine ⟨?_, fun j => ?_, fun j => (h j).2⟩
    · change 1 - 8 * δ < x i
      simpa [lo] using (h i).1
    · refine le_trans ?_ (h j).1.le
      change -1 ≤ lo j
      unfold lo
      split_ifs <;> linarith [D.tiny]
  have hv : volume.real B = 2 ^ n * (4 * δ) := by
    rw [Measure.real, Real.volume_pi_Ioc_toReal hlo]
    have hp (j : Fin n) : hi j - lo j = 2 * (if j = i then 4 * δ else 1) := by
      unfold lo hi
      split_ifs <;> ring
    simp_rw [hp]
    rw [Finset.prod_mul_distrib]
    simp
  have hfin : volume (cap i (1 - 8 * δ) ∩ cube n) ≠ ⊤ :=
    ne_top_of_le_ne_top (cube_body n).compact.measure_lt_top.ne (measure_mono inter_subset_right)
  have hm := measureReal_mono hs hfin
  change 4 * δ ≤ (Heat.U n).real _
  rw [Heat.U_eq, Measure.real, smul_apply, Measure.restrict_apply (cap_meas _ _),
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hv] at hm
  exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mpr hm

theorem cap_neg (hf : EvenLaw f) (i : Fin n) (a : ℝ) :
    (law f).real {x | a < -x i} = (law f).real (cap i a) := by
  have hm : MeasurableSet {x : Space n | a < -x i} := (measurable_pi_apply i).neg measurableSet_Ioi
  rw [real_law hf hm, real_law hf (cap_meas i a), ← integral_indicator hm,
    ← integral_indicator (cap_meas i a), ← integral_neg_eq_self (fun x => (cap i a).indicator f x)]
  apply integral_congr_ae
  filter_upwards with x
  simp [cap, indicator, hf.even]

theorem Data.cap_tail (D : Data f δ) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    (law f).real (cap i (1 + t)) ≤ δ * Real.exp (-(1 / (8 * δ) * t)) := by
  have hδ := D.pos
  let H := fun a => (law f).real (cap i a)
  have h1 : H 1 ≤ δ := by
    have h := law_le_tv D.hf (cube_body n).evenLaw (cap_meas i 1)
    rw [D.eq, cap_uniform_one, zero_add] at h
    exact h
  have h0 : Real.exp 1 * δ ≤ H (1 - 8 * δ) := by
    have h := law_le_tv (cube_body n).evenLaw D.hf (cap_meas i (1 - 8 * δ))
    rw [tv_symm, D.eq] at h
    unfold H
    linarith only [D.cap_uniform_lower i, h, mul_le_mul_of_nonneg_right
      Real.exp_one_lt_three.le hδ.le]
  rcases (show 0 ≤ H (1 + t) from measureReal_nonneg).eq_or_lt with h | h
  · change H (1 + t) ≤ _
    rw [← h]
    positivity
  let c := 1 / (8 * δ) * t
  let l := c / (1 + c)
  have hc : 0 < c := by unfold c; positivity
  have hl : 0 < l := by unfold l; positivity
  have hu : l < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlc : (1 + c) * l = c := mul_div_cancel₀ _ (by positivity)
  have hmix : l * (1 - 8 * δ) + (1 - l) * (1 + t) = 1 := by
    have hc' : c * (8 * δ) = t := by unfold c; field_simp
    linear_combination -(8 * δ) * hlc - (1 - l) * hc'
  have hpl := cap_log_concave D.hf i (1 - 8 * δ) (1 + t) hl hu
  rw [hmix] at hpl
  have hp := mul_pos (Real.exp_pos 1) hδ
  have hlower : (Real.exp 1 * δ) ^ l * H (1 + t) ^ (1 - l) ≤ δ :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le h0 hl.le)
      (Real.rpow_nonneg h.le _)).trans (hpl.trans h1)
  have hlog := Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos hp l) (Real.rpow_pos_of_pos h (1 - l))) hlower
  rw [Real.log_mul (Real.rpow_pos_of_pos hp l).ne' (Real.rpow_pos_of_pos h _).ne',
    Real.log_rpow hp, Real.log_rpow h, Real.log_mul (Real.exp_pos 1).ne' hδ.ne',
    Real.log_exp] at hlog
  change H (1 + t) ≤ δ * Real.exp (-c)
  rw [← Real.log_le_log_iff h (mul_pos hδ (Real.exp_pos _)),
    Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlog' := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 + c)
  rw [mul_add, ← mul_assoc, hlc, ← mul_assoc, show (1 + c) * (1 - l) = 1 by linarith] at hlog'
  linarith only [hlog']

def excess (x : Space n) : ℝ := max (‖x‖ - 1) 0

theorem excess_meas (n : ℕ) : Measurable (excess : Space n → ℝ) :=
  (measurable_id.norm.sub_const _).max measurable_const

theorem Data.excess_tail (D : Data f δ) {t : ℝ} (ht : 0 < t) :
    (law f).real {x | t < excess x} ≤
      (2 * (n : ℝ) * δ) * Real.exp (-(1 / (8 * δ) * t)) := by
  let : IsProbabilityMeasure (law f) := law_prob D.hf
  let S := fun i : Fin n => cap i (1 + t) ∪ {x : Space n | 1 + t < -x i}
  have hs : {x : Space n | t < excess x} ⊆ ⋃ i, S i := by
    intro x hx
    have hR : ¬ ‖x‖ ≤ 1 + t := by
      intro h
      exact (show t < excess x from hx).not_ge (max_le (by linarith) ht.le)
    rw [pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 1 + t)] at hR
    push Not at hR
    obtain ⟨i, hi⟩ := hR
    rw [Real.norm_eq_abs, lt_abs] at hi
    exact mem_iUnion.mpr ⟨i, hi⟩
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le S).trans ?_)
  calc
    _ ≤ ∑ _i : Fin n, 2 * (δ * Real.exp (-(1 / (8 * δ) * t))) := by
      refine Finset.sum_le_sum fun i _ => (measureReal_union_le _ _).trans ?_
      rw [cap_neg D.hf i]
      linarith [D.cap_tail i ht]
    _ = _ := by simp; ring

end Return
end CubeLocal
