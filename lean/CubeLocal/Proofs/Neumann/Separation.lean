-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann
open scoped CompactlySupported

/-! ## Positive separation on a compact space

A convex set of continuous functions containing all nonnegative functions but
no strictly negative constant has a common nonnegative expectation under some
probability. Separate at zero and use Riesz–Markov for the separating functional.
-/

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]

omit [Nonempty X] in
private theorem positive_interior {S : Set C(X, ℝ)}
    (hp : ∀ f : C(X, ℝ), 0 ≤ f → f ∈ S) : (1 : C(X, ℝ)) ∈ interior S := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1, zero_lt_one, fun f hf => hp _ (fun x => ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm] at hf
  have hlt := ((f - 1).norm_coe_le_norm x).trans_lt hf
  rw [Real.norm_eq_abs, sub_apply, one_apply, abs_lt] at hlt
  change 0 ≤ f x
  linarith

private theorem zero_not_interior {S : Set C(X, ℝ)}
    (hn : ∀ r : ℝ, r < 0 → r • (1 : C(X, ℝ)) ∉ S) : (0 : C(X, ℝ)) ∉ interior S := by
  intro h
  obtain ⟨ε, he, hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  refine hn (-(ε / 2)) (by linarith) (hs ?_)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos (half_pos he)]
  linarith

private theorem separate {S : Set C(X, ℝ)} (hc : Convex ℝ S)
    (hp : ∀ f : C(X, ℝ), 0 ≤ f → f ∈ S)
    (hn : ∀ r : ℝ, r < 0 → r • (1 : C(X, ℝ)) ∉ S) :
    ∃ L : C(X, ℝ) →L[ℝ] ℝ, L 1 = 1 ∧ ∀ f ∈ S, 0 ≤ L f := by
  have hi := positive_interior hp
  obtain ⟨l, hl⟩ := geometric_hahn_banach_point_open hc.interior isOpen_interior
    (zero_not_interior hn)
  simp only [map_zero] at hl
  have hl' := hl 1 hi
  have hcl : closure S ⊆ {f | 0 ≤ l f} := by
    rw [← hc.closure_interior_eq_closure_of_nonempty_interior ⟨1, hi⟩]
    exact closure_minimal (fun f hf => (hl f hf).le) (isClosed_le continuous_const l.continuous)
  refine ⟨(l 1)⁻¹ • l, ?_, fun f hf => ?_⟩
  · simp [hl'.ne']
  · exact mul_nonneg (inv_nonneg.mpr hl'.le) (hcl (subset_closure hf))

theorem positive_separation [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {S : Set C(X, ℝ)} (hc : Convex ℝ S)
    (hp : ∀ f : C(X, ℝ), 0 ≤ f → f ∈ S)
    (hn : ∀ r : ℝ, r < 0 → r • (1 : C(X, ℝ)) ∉ S) :
    ∃ σ : Measure X, IsProbabilityMeasure σ ∧ ∀ f ∈ S, 0 ≤ ∫ x, f x ∂σ := by
  obtain ⟨L, h1, hl⟩ := separate hc hp hn
  let L₀ : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f g => L.map_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun r f => L.map_smul r f.toContinuousMap }
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ L₀
    (fun f hf => hl f.toContinuousMap (hp _ hf))
  let σ := RealRMK.rieszMeasure Λ
  have he (f : C(X, ℝ)) : (∫ x, f x ∂σ) = L f :=
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv f)
  refine ⟨σ, ⟨?_⟩, fun f hf => (hl f hf).trans_eq (he f).symm⟩
  have hm : σ.real univ = 1 := by simpa using (he 1).trans h1
  have hσ : IsFiniteMeasure σ := by unfold σ; infer_instance
  rw [Measure.real] at hm
  rw [← ENNReal.ofReal_toReal (measure_ne_top σ univ), hm, ENNReal.ofReal_one]

end Neumann
end CubeLocal
