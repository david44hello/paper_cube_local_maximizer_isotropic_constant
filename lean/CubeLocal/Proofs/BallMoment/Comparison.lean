-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.Covariance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n}

/-- The part of (5.1) used in the gap comparison, isolated from the
two-level estimate. No strictness hypothesis is needed. -/
def VolumeEstimate (f : Density n) : Prop :=
  ((n : ℝ) + 2) * (vol (L f) - Z f) ≤ 2 * ∫ x, V f x * w f x

theorem volumeEstimate_iff (hf : EvenLaw f) :
    VolumeEstimate f ↔ ((n : ℝ) + 2) * (vol (L f) / Z f - 1) ≤
      2 * ∫ x, V f x * f x := by
  unfold VolumeEstimate
  rw [Vw_mass, ← mul_assoc, ← div_le_iff₀ (Z_pos hf), mul_div_assoc, sub_div, div_self (Z_pos hf).ne']

theorem log_bound (hn : 0 < n) (hf : EvenLaw f) (hvol : VolumeEstimate f) :
    ((n : ℝ) + 2) * Real.log (vol (L f) / Z f) ≤ 2 * ∫ x, V f x * f x :=
  (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (body hn hf).vol_pos (Z_pos hf))) (by positivity)).trans
    ((volumeEstimate_iff hf).mp hvol)

theorem gap_le (hn : 0 < n) (hf : EvenLaw f) (hvol : VolumeEstimate f) :
    gap (unif (L f)) ≤ gap f := by
  rw [gap_identity hn hf]
  linarith only [log_bound hn hf hvol]

theorem log_bound_strict (hn : 0 < n) (hf : EvenLaw f) (hvol : VolumeEstimate f)
    (h : vol (L f) ≠ Z f ∨ 0 < ∫ x, V f x * f x) :
    ((n : ℝ) + 2) * Real.log (vol (L f) / Z f) < 2 * ∫ x, V f x * f x := by
  by_cases he : vol (L f) = Z f
  · rw [he, div_self (Z_pos hf).ne', Real.log_one, mul_zero]
    exact mul_pos two_pos (h.resolve_left (not_not.mpr he))
  have hr : vol (L f) / Z f ≠ 1 := mt (div_eq_one_iff_eq (Z_pos hf).ne').mp he
  exact (mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos (body hn hf).vol_pos (Z_pos hf)) hr)
    (by positivity : 0 < (n : ℝ) + 2)).trans_le ((volumeEstimate_iff hf).mp hvol)

theorem gap_lt (hn : 0 < n) (hf : EvenLaw f) (hvol : VolumeEstimate f)
    (h : vol (L f) ≠ Z f ∨ 0 < ∫ x, V f x * f x) :
    gap (unif (L f)) < gap f := by
  rw [gap_identity hn hf]
  linarith only [log_bound_strict hn hf hvol h]

theorem gap_eq_forces (hn : 0 < n) (hf : EvenLaw f) (hvol : VolumeEstimate f)
    (he : gap f = gap (unif (L f))) :
    vol (L f) = Z f ∧ (∫ x, V f x * f x) = 0 := by
  have h : ¬ (vol (L f) ≠ Z f ∨ 0 < ∫ x, V f x * f x) :=
    fun h => (gap_lt hn hf hvol h).ne' he
  push Not at h
  exact ⟨h.1, h.2.antisymm (integral_nonneg fun x => mul_nonneg (V_nonneg hf x) (hf.nonneg x))⟩

end BallMoment
end CubeLocal
