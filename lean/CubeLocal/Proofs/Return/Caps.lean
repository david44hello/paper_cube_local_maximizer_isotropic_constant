-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Return.Peak
public import CubeLocal.Brunn.PDEFoundation.FunctionalInequalities.PrekopaLeindler.Induction

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Return

variable {n : ℕ} {f : Density n} {δ : ℝ}

def cap (i : Fin n) (a : ℝ) := {x : Space n | a < x i}

theorem cap_meas (i : Fin n) (a : ℝ) : MeasurableSet (cap i a) :=
  (measurable_pi_apply i) measurableSet_Ioi

def cut (f : Density n) (i : Fin n) (a : ℝ) : Space n → ℝ≥0∞ :=
  (cap i a).indicator fun x => ENNReal.ofReal (f x)

theorem cut_meas (hf : EvenLaw f) (i : Fin n) (a : ℝ) : Measurable (cut f i a) :=
  hf.usc.measurable.ennreal_ofReal.indicator (cap_meas i a)

theorem int_cut (f : Density n) (i : Fin n) (a : ℝ) :
    (∫⁻ x, cut f i a x) = law f (cap i a) := by
  rw [cut, lintegral_indicator (cap_meas i a), law_apply (cap_meas i a)]

/-- Prékopa's inequality applied directly to three halfspace restrictions. -/
theorem cap_log_concave (hf : EvenLaw f) (i : Fin n) (a b : ℝ)
    {l : ℝ} (hl : 0 < l) (hu : l < 1) :
    (law f).real (cap i a) ^ l * (law f).real (cap i b) ^ (1 - l) ≤
      (law f).real (cap i (l * a + (1 - l) * b)) := by
  let : IsProbabilityMeasure (law f) := law_prob hf
  have hm := sub_pos.mpr hu
  have h := PDE.PrekopaLeindlerProof.ennreal_vec n hl hu (cut_meas hf i a) (cut_meas hf i b)
    (cut_meas hf i (l * a + (1 - l) * b)) (by
      intro x y
      by_cases hx : x ∈ cap i a
      · by_cases hy : y ∈ cap i b
        · have hz : l • x + (1 - l) • y ∈ cap i (l * a + (1 - l) * b) :=
            add_lt_add (mul_lt_mul_of_pos_left hx hl) (mul_lt_mul_of_pos_left hy hm)
          rw [cut, cut, cut, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz,
            ENNReal.ofReal_rpow_of_nonneg (hf.nonneg x) hl.le,
            ENNReal.ofReal_rpow_of_nonneg (hf.nonneg y) hm.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf.nonneg x) _)]
          apply ENNReal.ofReal_le_ofReal
          simpa only [sub_sub_cancel] using hf.concave x y (1 - l) hm (by linarith)
        · rw [cut, cut, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hm, mul_zero]
          exact bot_le
      · rw [cut, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hl, zero_mul]
        exact bot_le)
  simp only [int_cut] at h
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) h
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_rpow] using hh

end Return
end CubeLocal
