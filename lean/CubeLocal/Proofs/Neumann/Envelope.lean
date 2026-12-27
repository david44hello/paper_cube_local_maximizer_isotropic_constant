-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Neumann.Dual
public import CubeLocal.Proofs.Neumann.Hamilton

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann


variable {n : ℕ} {f g : Density n} {τ ε : ℝ}

/-- Smooth finite minimum. At the terminal time the loss stays below the
chosen tolerance, independently of the size of the finite set. -/
theorem finite_envelope
    (hfg : ∀ x ∈ cube n, ∀ y ∈ cube n, f x + g y ≤ cost (x,y))
    (s : Finset (Box n)) (hε : 0 < ε) :
    ∃ F D : Curve n, Subsolution F D ∧
      (∀ x ∈ cube n, f x - ε ≤ F 1 x) ∧
      ∀ y ∈ s, ∀ t x, F t x ≤ cone y.val (g y.val) t x := by
  classical
  have hl (x : Space n) (hx : x ∈ cube n) (y : Box n) : f x ≤ cone y.val (g y.val) 1 x := by
    rw [cone, div_one]
    linarith [hfg x hx y.val y.property]
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    let y : Box n := ⟨0, (fun _ => by change (-1 : ℝ) ≤ 0; norm_num), fun _ => zero_le_one⟩
    exact ⟨_, _, cone_subsolution y.val (g y.val), fun x hx =>
      (sub_le_self _ hε.le).trans (hl x hx y), fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert y s _ ih =>
    obtain ⟨F,D,hS,h₁,h₂⟩ := ih (half_pos hε)
    let G := cone y.val (g y.val)
    refine ⟨_, _, hS.combine_soft (cone_subsolution y.val (g y.val)) (half_pos hε), ?_, ?_⟩
    · intro x hx
      have h : f x - ε / 2 ≤ min (F 1 x) (G 1 x) :=
        le_min (h₁ x hx) ((sub_le_self _ (half_pos hε).le).trans (hl x hx y))
      have hh := (soft_bounds (half_pos hε) (F 1 x) (G 1 x)).1
      change f x - ε ≤ soft _ (F 1 x) (G 1 x)
      linarith
    · intro z hz t x
      refine (soft_bounds (half_pos hε) (F t x) (G t x)).2.trans ?_
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact min_le_right ..
      · exact (min_le_left ..).trans (h₂ z hz t x)

/-- At any positive initial time a finite subcover controls the upper error.
Each point of Q can serve as its own center. -/
theorem envelope (hg : Continuous g)
    (hfg : ∀ x ∈ cube n, ∀ y ∈ cube n, f x + g y ≤ cost (x,y))
    (τ : ℝ) (hε : 0 < ε) :
    ∃ F D : Curve n, Subsolution F D ∧ (∀ x ∈ cube n, f x - ε ≤ F 1 x) ∧
      (∀ x ∈ cube n, F τ x ≤ ε - g x) := by
  let V (y : Box n) := {x | cone y.val (g y.val) τ x < ε - g x}
  have ho : ∀ y, IsOpen (V y) := fun y => isOpen_lt (cone_space _ _ _).continuous
    (continuous_const.sub hg)
  have hc : cube n ⊆ ⋃ y, V y := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩, ?_⟩
    change cone x (g x) τ x < ε - g x
    simp [cone, cost, sqNorm, hε]
  obtain ⟨s,hs⟩ := (show IsCompact (cube n) from isCompact_Icc).elim_finite_subcover V ho hc
  obtain ⟨F,D,hS,h₁,h₂⟩ := finite_envelope hfg s hε
  refine ⟨F, D, hS, h₁, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
  exact (h₂ y hy τ x).trans (le_of_lt hxy)

end Neumann
end CubeLocal
