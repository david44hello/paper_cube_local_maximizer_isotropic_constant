-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Neumann.Endpoints

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann
open Heat

/-!
## The Neumann transport comparison on the cube

The flux is the L² limit of the gradients of the finite Neumann inverses.
Testing against arbitrary C¹ functions identifies its divergence, using the
initial heat limit to recover the original perturbation. Thus no smoothing of
the endpoints or compactness assumption on transport costs is necessary.

For this path, `path_coupling` proves the dynamic upper bound from first
principles. It integrates smooth Hamilton–Jacobi tests, approximates the dual
constraints by finite smooth minima, then separates a convex set of continuous
functions and represents the separating functional by a measure.
-/

variable {n : ℕ} {z : Density n} {M δ : ℝ}

/-- The quantitative comparison at the level of actual couplings. -/
theorem comparison_coupling (hM : 1 ≤ M) (hm : (∫ x, z x) = 1)
    (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ M * unif (cube n) x) :
    ∃ γ : Measure (Space n × Space n), γ.map Prod.fst = law z ∧
      γ.map Prod.snd = law (unif (cube n)) ∧ Integrable cost γ ∧
      (∫ p, cost p ∂γ) ≤ 4 *
        ∫ t in Ioi 0, ∫ x, perturbation z x * P t (perturbation z) x ∂U n := by
  have ht : tv z (unif (cube n)) ≤ 2 * (tv z (unif (cube n)) / 2) := by linarith
  have h := perturbation_data hM hm hz ht
  obtain ⟨γ, h₁, h₀, hi, hc⟩ := path_coupling h ((perturbation_bounds hz).mono fun _ hx => hx.1)
  exact ⟨γ, h₁.trans (terminal hz hm h.integrable), h₀.trans (initial h.integrable), hi,
    hc.trans (action_bound h)⟩

/-- Equation (transheat) of §9.2. Only the probability normalization and the
bounded density relative to the cube are required. -/
theorem transport_comparison (hM : 1 ≤ M) (hm : (∫ x, z x) = 1)
    (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ M * unif (cube n) x) : TransportComparison z := by
  obtain ⟨γ, h₁, h₀, hi, hc⟩ := comparison_coupling hM hm hz
  unfold TransportComparison w2sq
  refine le_trans (csInf_le ?_ ?_) hc
  · refine ⟨0, ?_⟩
    rintro _ ⟨γ', _, _, _, rfl⟩
    apply integral_nonneg
    intro p
    simp only [Pi.zero_apply, cost, sqNorm]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact ⟨γ, h₁, h₀, hi, rfl⟩

/-- The bound of §9.1 is a valid choice of the relative density constant. -/
theorem returned_comparison (hm : (∫ x, z x) = 1)
    (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ returnedFactor n * unif (cube n) x) :
    TransportComparison z := by
  refine transport_comparison ?_ hm hz
  unfold returnedFactor
  exact le_add_of_nonneg_left (by positivity)

/-- The complete estimate on the returned law, with the same dimension-free
constant as the time split, multiplied by four. -/
theorem returned_w2sq (hn : 2 ≤ n) (hm : (∫ x, z x) = 1)
    (hz : ∀ᵐ x, 0 ≤ z x ∧ z x ≤ returnedFactor n * unif (cube n) x)
    (htv : tv z (unif (cube n)) ≤ 2 * δ) :
    w2sq z (unif (cube n)) ≤ 4 * timeConstant * phi n δ :=
  returned_w2sq_of_comparison hn hm hz htv (returned_comparison hm hz)

end Neumann
end CubeLocal
