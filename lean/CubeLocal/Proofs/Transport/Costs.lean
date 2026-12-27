-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.FiniteCoupling
public import CubeLocal.Proofs.BallMoment.Covariance
public import CubeLocal.Proofs.FrameChange
public import CubeLocal.Proofs.Frame

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Transport

variable {n : ℕ} {f g : Density n}

def costs (f g : Density n) : Set ℝ :=
  {c | ∃ μ : Measure (Space n × Space n), μ.map Prod.fst = law f ∧
    μ.map Prod.snd = law g ∧ Integrable cost μ ∧ c = ∫ z, cost z ∂μ}

theorem costs_nonneg {c : ℝ} (hc : c ∈ costs f g) : 0 ≤ c := by
  obtain ⟨μ, _, _, _, rfl⟩ := hc
  apply integral_nonneg
  intro z
  change 0 ≤ ∑ i, ((z.1 - z.2) i)^2
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem costs_nonempty (hf : EvenLaw f) (hg : EvenLaw g) : (costs f g).Nonempty := by
  obtain ⟨μ, h₁, h₂, hi⟩ := finite_coupling hf hg
    (fun i => BallMoment.cov_integrable hf i i) (fun i => BallMoment.cov_integrable hg i i)
  exact ⟨_, μ, h₁, h₂, hi, rfl⟩

theorem w2sq_le {c : ℝ} (hc : c ∈ costs f g) : w2sq f g ≤ c :=
  csInf_le ⟨0, fun _ hx => costs_nonneg hx⟩ hc

theorem sq_nonnegative (hf : EvenLaw f) (hg : EvenLaw g) : 0 ≤ w2sq f g :=
  le_csInf (costs_nonempty hf hg) fun _ hc => costs_nonneg hc

/-- Equivalence between infimizing the quadratic costs and squaring the
infimum of their square roots. -/
theorem square_inf {s : Set ℝ} (hne : s.Nonempty) (hn : ∀ x ∈ s, 0 ≤ x) :
    sInf s = (sInf (Real.sqrt '' s)) ^ 2 := by
  have hz : 0 ≤ sInf s := le_csInf hne hn
  have hb : BddBelow s := ⟨0, hn⟩
  have hm : ∀ y ∈ Real.sqrt '' s, 0 ≤ y := by
    rintro _ ⟨x, _, rfl⟩
    exact Real.sqrt_nonneg _
  have hs : sInf (Real.sqrt '' s) = Real.sqrt (sInf s) := by
    refine le_antisymm ?_ (le_csInf (hne.image _) ?_)
    · have hsq : sInf (Real.sqrt '' s) ^ 2 ≤ sInf s := by
        apply le_csInf hne
        intro x hx
        have h := csInf_le (show BddBelow (Real.sqrt '' s) from ⟨0, hm⟩) (mem_image_of_mem _ hx)
        exact (pow_le_pow_left₀ (le_csInf (hne.image _) hm) h 2).trans_eq
          (Real.sq_sqrt (hn x hx))
      exact (Real.le_sqrt (le_csInf (hne.image _) hm) hz).mpr hsq
    · rintro _ ⟨x, hx, rfl⟩
      exact Real.sqrt_le_sqrt (csInf_le hb hx)
  rw [hs, Real.sq_sqrt hz]

theorem w2sq_eq (hf : EvenLaw f) (hg : EvenLaw g) :
    w2sq f g = (sInf (Real.sqrt '' costs f g)) ^ 2 :=
  square_inf (costs_nonempty hf hg) fun _ h => costs_nonneg h

def reference (O : Frame n) : Set (Space n) := dilate (Real.sqrt 3) (O '' cube n)

theorem reference_body (O : Frame n) : Body (reference O) :=
  (frame_cube O).frame (stdFrame n)

theorem ortho_id (n : ℕ) : ortho (LinearEquiv.refl ℝ (Space n)) := fun _ => rfl

theorem transportSq_eq (hf : EvenLaw f) :
    transportSq f = (⨅ O : {O : Frame n // ortho O},
      Real.sqrt (w2sq f (unif (reference O.val)))) ^ 2 := by
  let F := fun O : {O : Frame n // ortho O} => w2sq f (unif (reference O.val))
  have he : (range F).Nonempty := ⟨_, ⟨LinearEquiv.refl ℝ _, ortho_id n⟩, rfl⟩
  have hn : ∀ r ∈ range F, 0 ≤ r := by
    rintro _ ⟨O, rfl⟩
    exact sq_nonnegative hf (reference_body O.val).evenLaw
  have h := square_inf he hn
  rw [← Set.range_comp] at h
  exact h

end Transport
end CubeLocal
