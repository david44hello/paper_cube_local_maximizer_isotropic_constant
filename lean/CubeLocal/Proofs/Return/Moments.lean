-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Return.Tails

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Return

variable {n : ℕ} {f : Density n} {δ : ℝ}

private theorem gamma_scaled (hδ : 0 < δ) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(1 / (8 * δ) * t))) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-(1 / (8 * δ) * t))) =
      (8 * δ) ^ (k + 1) * k.factorial := by
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < (k : ℝ) + 1) (by positivity : 0 < 1 / (8 * δ))
  rw [Real.Gamma_nat_eq_factorial, one_div_one_div, ← Nat.cast_succ, Real.rpow_natCast] at hi
  simp only [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast] at hi
  exact ⟨Integrable.of_integral_ne_zero (hi.trans_ne (by positivity)), hi⟩

theorem excess_nonneg (x : Space n) : 0 ≤ excess x := le_max_right _ _

/-- Layer cake and the exponential cap bound give every positive integer moment.
The coupling below needs only the second and fourth. -/
theorem Data.excess_moment (D : Data f δ) (k : ℕ) :
    Integrable (fun x => excess x ^ (k + 1)) (law f) ∧
    (∫ x, excess x ^ (k + 1) ∂law f) ≤
      (2 * (n : ℝ) * δ * (k + 1)) * ((8 * δ) ^ (k + 1) * k.factorial) := by
  let : IsProbabilityMeasure (law f) := law_prob D.hf
  have hδ := D.pos
  let a := 2 * (n : ℝ) * δ
  let c := 1 / (8 * δ)
  have ha : 0 ≤ a := by unfold a; positivity
  let g := fun t : ℝ => ((k : ℝ) + 1) * t ^ k
  have hgi : ∀ t > 0, IntervalIntegrable g volume 0 t := fun t _ =>
    (show Continuous g from continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  have hgn (t : ℝ) (ht : 0 < t) : 0 ≤ g t := by unfold g; positivity
  have he := lintegral_comp_eq_lintegral_meas_lt_mul (law f) (Eventually.of_forall
    (show ∀ x : Space n, 0 ≤ excess x from excess_nonneg))
    (excess_meas n).aemeasurable hgi (ae_restrict_of_forall_mem measurableSet_Ioi hgn)
  have hpow (x : Space n) : (∫ t in (0 : ℝ)..excess x, g t) = excess x ^ (k + 1) := by
    unfold g
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, mul_div_cancel₀ _ (by positivity)]
  simp_rw [hpow] at he
  obtain ⟨hi, hv⟩ := gamma_scaled hδ k
  let M := a * (k + 1) * ((8 * δ) ^ (k + 1) * (k.factorial : ℝ))
  have hM : 0 ≤ M := by unfold M; positivity
  have hb : (∫⁻ x, ENNReal.ofReal (excess x ^ (k + 1)) ∂law f) ≤ ENNReal.ofReal M := by
    rw [he]
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
          (a * (k + 1) * (t ^ k * Real.exp (-(c * t)))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 := mem_Ioi.mp ht
        have heq : a * (k + 1) * (t ^ k * Real.exp (-(c * t))) =
            (a * Real.exp (-(c * t))) * g t := by unfold g; ring
        rw [heq, ENNReal.ofReal_mul' (hgn t ht0)]
        apply mul_le_mul_left
        have h := ENNReal.ofReal_le_ofReal (D.excess_tail ht0)
        rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
      _ = ENNReal.ofReal M := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
            have := mem_Ioi.mp ht
            positivity), integral_const_mul, hv]
  have hn : 0 ≤ᵐ[law f] fun x => excess x ^ (k + 1) :=
    Eventually.of_forall fun x => pow_nonneg (excess_nonneg _) _
  have hI : Integrable (fun x => excess x ^ (k + 1)) (law f) :=
    ⟨((excess_meas n).pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hn, ENNReal.ofReal_le_ofReal_iff hM] at hb
  exact ⟨hI, hb⟩

def budget (x : Space n) : ℝ :=
  4 * (n : ℝ) * excess x ^ 2 + 9 * (n : ℝ) ^ 5 * excess x ^ 4

theorem Data.budget_bound (D : Data f δ) :
    Integrable budget (law f) ∧ (∫ x, budget x ∂law f) ≤ 23 * δ ^ 2 := by
  obtain ⟨hi, hi'⟩ := D.excess_moment 1
  obtain ⟨hj, hj'⟩ := D.excess_moment 3
  norm_num [Nat.factorial] at hi' hj'
  have h₂ := hi.const_mul (4 * (n : ℝ))
  have h₄ := hj.const_mul (9 * (n : ℝ) ^ 5)
  refine ⟨h₂.add h₄, ?_⟩
  unfold budget
  rw [integral_add h₂ h₄, integral_const_mul, integral_const_mul]
  have hδ := D.pos
  have hn := D.n_sq.le
  calc
    _ ≤ 1024 * ((n : ℝ) ^ 2 * δ) * δ ^ 2 + 1769472 * ((n : ℝ) ^ 2 * δ)^3 * δ ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ 4 * (n : ℝ)),
        mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ 9 * (n : ℝ)^5)]
    _ ≤ 1024 * (1 / 64) * δ ^ 2 + 1769472 * (1 / 64)^3 * δ ^ 2 := by gcongr
    _ ≤ 23 * δ ^ 2 := by nlinarith [sq_nonneg δ]

end Return
end CubeLocal
