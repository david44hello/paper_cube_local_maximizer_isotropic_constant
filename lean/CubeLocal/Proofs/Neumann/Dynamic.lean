-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Neumann.Green

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann
open Heat

/-! ## General dynamic transport interface

The reference probability can be any compactly supported probability on coordinate
space. The velocity is represented by the flux j relative to that reference.
Its kinetic energy is ‖j‖² / ρ, with value zero on vacuum, where j must vanish.
All integrability conditions below concern ordinary real Bochner integrals.
-/

abbrev Curve (n : ℕ) := ℝ → Density n
abbrev Flux (n : ℕ) := ℝ → Space n → Vec n

variable {n : ℕ}

def marginal (μ : Measure (Space n)) (ρ : Curve n) (s : ℝ) : Measure (Space n) :=
  μ.withDensity fun x => ENNReal.ofReal (ρ s x)

def kinetic (ρ : Curve n) (j : Flux n) (s : ℝ) (x : Space n) : ℝ :=
  ‖j s x‖ ^ 2 / ρ s x

def power (μ : Measure (Space n)) (ρ : Curve n) (j : Flux n) (s : ℝ) : ℝ :=
  ∫ x, kinetic ρ j s x ∂μ

def action (μ : Measure (Space n)) (ρ : Curve n) (j : Flux n) : ℝ :=
  ∫ s in Icc 0 1, power μ ρ j s

/-- The continuity equation tested by all C¹ functions of space, in a form
with continuously differentiable moments. -/
structure Admissible (μ : Measure (Space n)) (ρ : Curve n) (j : Flux n) : Prop where
  density_meas : Measurable (Function.uncurry ρ)
  flux_meas : Measurable (Function.uncurry j)
  nonneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ ρ s x
  vacuum : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ρ s x = 0 → j s x = 0
  mass : ∀ s ∈ Icc (0 : ℝ) 1, (∫ x, ρ s x ∂μ) = 1
  weak_continuous : ∀ f : Density n, Continuous f →
    ContinuousOn (fun s => ∫ x, f x * ρ s x ∂μ) (Icc 0 1)
  test_integrable : ∀ f : Density n, ContDiff ℝ 1 f → ∀ s ∈ Icc (0 : ℝ) 1,
    Integrable (fun x => ⟪j s x, grad f x⟫_ℝ) μ
  test_continuous : ∀ f : Density n, ContDiff ℝ 1 f →
    ContinuousOn (fun s => ∫ x, ⟪j s x, grad f x⟫_ℝ ∂μ) (Icc 0 1)
  equation : ∀ f : Density n, ContDiff ℝ 1 f → ∀ s ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun u => ∫ x, f x * ρ u x ∂μ) (∫ x, ⟪j s x, grad f x⟫_ℝ ∂μ) s
  kinetic_integrable : ∀ s ∈ Icc (0 : ℝ) 1, Integrable (kinetic ρ j s) μ
  power_integrable : IntegrableOn (power μ ρ j) (Icc 0 1)

theorem measurable_power (μ : Measure (Space n)) [SFinite μ] {ρ : Curve n} {j : Flux n}
    (hr : Measurable (Function.uncurry ρ)) (hj : Measurable (Function.uncurry j)) :
    Measurable (power μ ρ j) := by
  have hm : Measurable (Function.uncurry (kinetic ρ j)) := (hj.norm.pow_const _).div hr
  exact hm.stronglyMeasurable.integral_prod_right.measurable

end Neumann
end CubeLocal
