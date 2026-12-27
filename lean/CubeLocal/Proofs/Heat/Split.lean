-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Real.Pi.Bounds
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace CubeLocal
namespace Heat

/-- The first nonconstant eigenvalue on the side of length two. -/
def rate : ℝ := π ^ 2 / 4

theorem one_le_rate : 1 ≤ rate := by
  unfold rate
  nlinarith [Real.pi_gt_three]

theorem rate_pos : 0 < rate := zero_lt_one.trans_le one_le_rate

/-- The two pointwise bounds of §9.2. The energy is measured relative to uniform
probability. Neither time integrability nor any integral bound is assumed. -/
structure Estimates (n : ℕ) (δ A C₀ : ℝ) (E : ℝ → ℝ) : Prop where
  measurable : Measurable E
  nonneg : ∀ t, 0 < t → 0 ≤ E t
  short : ∀ t, 0 < t → t ≤ 1 →
    E t ≤ A * min δ (δ ^ 2 * (C₀ / √t) ^ n)
  long : ∀ t, 1 ≤ t →
    E t ≤ A * min δ (δ ^ 2 * C₀ ^ n) * exp (-rate * (t - 1))

/-- Time at which the two small-time majorants coincide. -/
def splitTime (n : ℕ) (δ C₀ : ℝ) : ℝ := C₀ ^ 2 * δ ^ (2 / (n : ℝ))

variable {n : ℕ} {δ A C₀ u p : ℝ} {E : ℝ → ℝ}

/-- Exact power integral on the middle time interval. -/
theorem middle_power (hu : 0 < u) (hu' : u ≤ 1) (hp : 1 < p) :
    (∫ t in Ioc u 1, u ^ p * t ^ (-p)) = (u - u ^ p) / (p - 1) := by
  have he : u ^ p * u ^ (-p + 1) = u := by
    rw [← rpow_add hu, show p + (-p + 1) = 1 by ring, rpow_one]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hu',
      integral_rpow (.inr ⟨by linarith, notMem_uIcc_of_lt hu zero_lt_one⟩),
      one_rpow, ← mul_div_assoc, mul_sub, mul_one, he, show -p + 1 = -(p - 1) by ring,
      div_neg, ← neg_div, neg_sub]

/-- The critical exponent gives a logarithm. -/
theorem middle_log (hu : 0 < u) (hu' : u ≤ 1) :
    (∫ t in Ioc u 1, u ^ (1 : ℝ) * t ^ (-(1 : ℝ))) = u * log (1 / u) := by
  simp only [rpow_neg_one, rpow_one]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hu', integral_inv_of_pos hu zero_lt_one]

theorem splitTime_pow (hn : 2 ≤ n) (hδ : 0 ≤ δ) (hC : 1 ≤ C₀) :
    splitTime n δ C₀ ^ ((n : ℝ) / 2) = δ * C₀ ^ n := by
  have hC' : 0 ≤ C₀ := zero_le_one.trans hC
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold splitTime
  rw [mul_rpow (sq_nonneg _) (rpow_nonneg hδ _), ← rpow_two, ← rpow_mul hC',
      ← rpow_mul hδ, show 2 * ((n : ℝ) / 2) = n by ring,
      show 2 / (n : ℝ) * (n / 2) = 1 by field_simp, rpow_one, rpow_natCast, mul_comm]

theorem short_scale (hn : 2 ≤ n) (hδ : 0 ≤ δ) (hC : 1 ≤ C₀) {t : ℝ} (ht : 0 < t) :
    A * (δ ^ 2 * (C₀ / √t) ^ n) =
      A * δ * (splitTime n δ C₀ ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2))) := by
  have hr : (√t) ^ n = t ^ ((n : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast ht.le, show 1 / (2 : ℝ) * n = n / 2 by ring]
  rw [splitTime_pow hn hδ hC, div_pow, hr, rpow_neg ht.le]
  ring

namespace Estimates

theorem initial (h : Estimates n δ A C₀ E) (hA : 0 ≤ A) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    IntegrableOn E (Ioc 0 u) ∧ (∫ t in Ioc 0 u, E t) ≤ A * δ * u := by
  have hle : ∀ t ∈ Ioc 0 u, E t ≤ A * δ := fun t ht =>
    (h.short t ht.1 (ht.2.trans hu')).trans (mul_le_mul_of_nonneg_left (min_le_left ..) hA)
  have hi : IntegrableOn (fun _ => A * δ) (Ioc 0 u) := integrableOn_const
  have he : IntegrableOn E (Ioc 0 u) := by
    apply Integrable.mono' hi h.measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (h.nonneg t ht.1)]
    exact hle t ht
  refine ⟨he, (setIntegral_mono_on he hi measurableSet_Ioc hle).trans_eq ?_⟩
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hu, sub_zero, smul_eq_mul, mul_comm]

theorem tail (h : Estimates n δ A C₀ E) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hC : 1 ≤ C₀) :
    IntegrableOn E (Ioi 1) ∧ (∫ t in Ioi 1, E t) ≤ A * min δ (δ ^ 2 * C₀ ^ n) := by
  let B := A * min δ (δ ^ 2 * C₀ ^ n)
  have hC' : 0 ≤ C₀ := zero_le_one.trans hC
  have hB : 0 ≤ B := mul_nonneg hA (le_min hδ (by positivity))
  have hle : ∀ t ∈ Ioi (1 : ℝ), E t ≤ B * exp 1 * exp (-t) := by
    intro t ht
    rw [mul_assoc, ← exp_add]
    refine (h.long t (le_of_lt ht)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB)
    have ht' : 1 < t := ht
    nlinarith [mul_nonneg (sub_nonneg.mpr one_le_rate) (sub_nonneg.mpr ht'.le)]
  have hi : IntegrableOn (fun t => B * exp 1 * exp (-t)) (Ioi (1 : ℝ)) :=
    (integrableOn_exp_neg_Ioi 1).const_mul _
  have he : IntegrableOn E (Ioi 1) := by
    apply Integrable.mono' hi h.measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (h.nonneg t (zero_lt_one.trans ht))]
    exact hle t ht
  refine ⟨he, (setIntegral_mono_on he hi measurableSet_Ioi hle).trans_eq ?_⟩
  rw [integral_const_mul, integral_exp_neg_Ioi, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem integrable (h : Estimates n δ A C₀ E) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hC : 1 ≤ C₀) :
    IntegrableOn E (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (h.initial hA zero_le_one le_rfl).1.union (h.tail hA hδ hC).1

theorem middle (h : Estimates n δ A C₀ E) (hn : 2 ≤ n) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C₀) (hu : 0 < u) (hs : u = splitTime n δ C₀) :
    (∫ t in Ioc u 1, E t) ≤ A * δ *
      ∫ t in Ioc u 1, u ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2)) := by
  have he := (h.initial hA zero_le_one le_rfl).1.mono_set
    (Ioc_subset_Ioc hu.le (le_refl (1 : ℝ)))
  rw [← integral_const_mul]
  refine setIntegral_mono_on he ?_ measurableSet_Ioc ?_
  · refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    apply continuousOn_const.mul
    apply continuousOn_const.mul
    exact continuousOn_id.rpow_const fun t ht => .inl (hu.trans_le ht.1).ne'
  · intro t ht
    have ht' := hu.trans ht.1
    rw [hs, ← short_scale hn hδ hC ht']
    exact (h.short t ht' ht.2).trans (mul_le_mul_of_nonneg_left (min_le_right ..) hA)

theorem at_one (h : Estimates n δ A C₀ E) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hC : 1 ≤ C₀) :
    (∫ t in Ioi 0, E t) ≤ (∫ t in Ioc 0 1, E t) + A * min δ (δ ^ 2 * C₀ ^ n) := by
  obtain ⟨ht, hbound⟩ := h.tail hA hδ hC
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (h.initial hA zero_le_one le_rfl).1 ht]
  exact add_le_add_right hbound _

theorem coarse (h : Estimates n δ A C₀ E) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hC : 1 ≤ C₀) :
    (∫ t in Ioi 0, E t) ≤ 2 * (A * δ) := by
  refine (h.at_one hA hδ hC).trans ?_
  rw [two_mul]
  exact add_le_add (by simpa using (h.initial hA zero_le_one le_rfl).2)
    (mul_le_mul_of_nonneg_left (min_le_left ..) hA)

/-- The two end intervals each cost at most A δ u. -/
theorem split (h : Estimates n δ A C₀ E) (hn : 2 ≤ n) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C₀) (hu : 0 < u) (hu' : u ≤ 1) (hs : u = splitTime n δ C₀) :
    (∫ t in Ioi 0, E t) ≤ A * δ * u + A * δ *
      (∫ t in Ioc u 1, u ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2))) + A * δ * u := by
  have he := (h.initial hA zero_le_one le_rfl).1.mono_set
    (Ioc_subset_Ioc hu.le (le_refl (1 : ℝ)))
  refine (h.at_one hA hδ hC).trans (add_le_add ?_ ?_)
  · rw [← Ioc_union_Ioc_eq_Ioc hu.le hu', setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (h.initial hA hu.le hu').1 he]
    exact add_le_add (h.initial hA hu.le hu').2 (h.middle hn hA hδ hC hu hs)
  · calc
      _ ≤ A * (δ ^ 2 * C₀ ^ n) := mul_le_mul_of_nonneg_left (min_le_right ..) hA
      _ = A * δ * u ^ ((n : ℝ) / 2) := by rw [hs, splitTime_pow hn hδ hC]; ring
      _ ≤ A * δ * u := mul_le_mul_of_nonneg_left
        (rpow_le_self_of_le_one hu.le hu' (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                              linarith)) (mul_nonneg hA hδ)

end Estimates

/-- The factor multiplying δ^(1 + 2/n) in the exact definition of phi. -/
def weight (n : ℕ) (δ : ℝ) : ℝ := if n = 2 then log (exp 1 + 1 / δ) else 1

theorem weight_ge_one (n : ℕ) (hδ : 0 ≤ δ) : 1 ≤ weight n δ := by
  unfold weight
  split
  · exact (log_exp 1).symm.le.trans (log_le_log (exp_pos _) (le_add_of_nonneg_right (by positivity)))
  · exact le_rfl

theorem scale_eq_phi (n : ℕ) (hδ : 0 < δ) (C₀ : ℝ) :
    δ * splitTime n δ C₀ * weight n δ = C₀ ^ 2 * phi n δ := by
  unfold splitTime weight phi
  rw [ite_eq_right hδ.ne']
  by_cases hn : n = 2
  · subst n
    norm_num
    ring
  · rw [ite_eq_right hn, ite_eq_right hn, rpow_add hδ, rpow_one]
    ring

theorem middle_uniform (hn : 2 ≤ n) (hδ : 0 < δ) (hC : 1 ≤ C₀)
    (hu : 0 < u) (hu' : u ≤ 1) (hs : u = splitTime n δ C₀) :
    (∫ t in Ioc u 1, u ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2))) ≤ 2 * u * weight n δ := by
  by_cases hn' : n = 2
  · subst n
    have hδu : δ ≤ u := by
      rw [hs, splitTime]
      norm_num
      nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ C₀ ^ 2 by nlinarith) hδ.le]
    have hl : log (1 / u) ≤ weight 2 δ := by
      rw [weight, ite_eq_left rfl]
      exact log_le_log (by positivity) ((one_div_le_one_div_of_le hδ hδu).trans
        (le_add_of_nonneg_left (exp_pos _).le))
    rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, middle_log hu hu']
    exact (mul_le_mul_of_nonneg_left hl hu.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (weight_ge_one 2 hδ.le)))
  · have hn₃ : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    rw [middle_power hu hu' (by linarith), weight, ite_eq_right hn', mul_one]
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < n / 2 - 1)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hn₃ hu.le, rpow_nonneg hu.le ((n : ℝ) / 2)]

/-- Quantitative Neumann time split, uniform in every dimension n ≥ 2.
No upper bound on δ is needed. -/
theorem Estimates.integral_le (h : Estimates n δ A C₀ E) (hn : 2 ≤ n)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hC : 1 ≤ C₀) :
    (∫ t in Ioi 0, E t) ≤ (4 * A * C₀ ^ 2) * phi n δ := by
  rcases hδ.eq_or_lt with hz | hd
  · subst δ
    simpa [phi] using h.coarse hA le_rfl hC
  let u := splitTime n δ C₀
  have hC' : 0 < C₀ := zero_lt_one.trans_le hC
  have hu : 0 < u := by unfold u splitTime; positivity
  have hw := weight_ge_one n hd.le
  have ha := mul_nonneg hA hd.le
  have hb : A * δ * u ≤ A * δ * u * weight n δ :=
    le_mul_of_one_le_right (mul_nonneg ha hu.le) hw
  calc
    _ ≤ 4 * (A * δ * u * weight n δ) := by
      rcases le_total 1 u with hbig | hsmall
      · have hl := le_mul_of_one_le_right ha hbig
        linarith [h.coarse hA hd.le hC]
      · refine (h.split hn hA hd.le hC hu hsmall rfl).trans ?_
        have hm := mul_le_mul_of_nonneg_left (middle_uniform hn hd hC hu hsmall rfl) ha
        linarith
    _ = 4 * A * (δ * u * weight n δ) := by ring
    _ = _ := by rw [scale_eq_phi n hd C₀]; ring

end Heat
end CubeLocal
