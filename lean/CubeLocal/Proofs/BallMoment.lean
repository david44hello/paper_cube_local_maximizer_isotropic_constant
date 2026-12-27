-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.BallMoment.Fixed
public import CubeLocal.Proofs.BallMoment.Ray
public import CubeLocal.Proofs.BallMoment.Comparison

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace BallMoment

variable {n : ℕ} {f : Density n}

/-- Strictness in (5.2) requires only weak (5.1). -/
theorem gap_strict_unless_uniform (hn : 0 < n) (hf : EvenLaw f) (hvol : VolumeEstimate f)
    (hnu : ¬ ∃ K, Body K ∧ f =ᵐ[volume] unif K) : gap (unif (L f)) < gap f := by
  apply gap_lt hn hf hvol
  exact Or.inr (lt_of_le_of_ne' (integral_nonneg fun x =>
    mul_nonneg (V_nonneg hf x) (hf.nonneg x)) (mt (Vf_zero_iff_uniform hf).mp hnu))

/-- Equality detects uniformity on a symmetric convex body and even gives
pointwise agreement with the uniform density of the moment body. -/
theorem gap_eq_iff_uniform_L (hn : 0 < n) (hf : EvenLaw f) (hvol : VolumeEstimate f) :
    gap f = gap (unif (L f)) ↔ f = unif (L f) :=
  ⟨fun h => uniform_L hf (gap_eq_forces hn hf hvol h).2, fun h => congrArg gap h⟩

theorem gap_eq_iff_uniform (hn : 0 < n) (hf : EvenLaw f) (hvol : VolumeEstimate f) :
    gap f = gap (unif (L f)) ↔ ∃ K, Body K ∧ f =ᵐ[volume] unif K := by
  rw [gap_eq_iff_uniform_L hn hf hvol, ← Vf_zero_iff_uniform hf]
  exact ⟨fun h => Vf_zero_of_uniform hf h.eventuallyEq, uniform_L hf⟩

/-- The moment and gap conclusions of Lemma 5.1, with the separate volume
estimate as the only extra input. -/
theorem comparison (hn : 0 < n) (hf : EvenLaw f)
    (hvol : ((n : ℝ) + 2) * (vol (L f) - Z f) ≤ 2 * ∫ x, V f x * w f x) :
    Body (L f) ∧
    (∀ i j : Fin n, (∫ x in L f, x i * x j) = ∫ x, x i * x j * w f x) ∧
    cov f = (vol (L f) / Z f) • cov (unif (L f)) ∧
    gap f = gap (unif (L f)) + 2 * (∫ x, V f x * f x) -
      ((n : ℝ) + 2) * Real.log (vol (L f) / Z f) ∧
    gap (unif (L f)) ≤ gap f ∧
    (gap f = gap (unif (L f)) ↔ ∃ K, Body K ∧ f =ᵐ[volume] unif K) :=
  ⟨body hn hf, second_moment hf, covariance hn hf, gap_identity hn hf,
    gap_le hn hf hvol, gap_eq_iff_uniform hn hf hvol⟩

end BallMoment
end CubeLocal
