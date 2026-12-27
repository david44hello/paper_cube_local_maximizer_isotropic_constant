-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Transport.Polar
public import CubeLocal.Proofs.PhiBounds
public import CubeLocal.Proofs.Upper

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Transport
open Matrix
variable {n : ℕ} {f g : Density n}

theorem phi_nonnegative (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi n x := by
  have h := phi_mono n hn (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx) hx
  simpa [show phi n 0 = 0 by simp [phi]] using h

theorem phi_from_frames (hn : 2 ≤ n) (f : Density n) (r C : ℝ) (hd : distCube f < r)
    (h : ∀ A : Frame n, tv f (unif (A '' cube n)) < r →
      transportSq f ≤ C * phi n (tv f (unif (A '' cube n)))) :
    transportSq f ≤ C * phi n (distCube f) := by
  let F := fun x => C * phi n (max x 0)
  have hc : ContinuousAt F (distCube f) := by
    have hp : ContinuousWithinAt (phi n) (Ici 0) (max (distCube f) 0) :=
      phi_continuous_nonneg n hn (le_max_right _ _)
    have hm : Tendsto (fun x : ℝ => max x 0) (𝓝 (distCube f))
        (𝓝[Ici 0] (max (distCube f) 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun x => le_max_right x 0)⟩
      exact (continuous_id.max continuous_const).continuousAt
    exact tendsto_const_nhds.mul (hp.tendsto.comp hm)
  have hv (A : Frame n) (ha : tv f (unif (A '' cube n)) < r) :
      transportSq f ≤ F (tv f (unif (A '' cube n))) := by
    simpa only [F, max_eq_left (tv_nonneg _ _)] using h A ha
  simpa only [F, max_eq_left (distCube_nonneg f)] using limit_at_cube f F _ _ hd hc hv

/-- The conversion to the gap uses only the explicit lower estimate in the
total variation neighborhood. In particular the constant is uniform in n. -/
theorem rates_from_tv {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hl : Neighborhood c)
    (ht : ∀ (m : ℕ), 2 ≤ m → ∀ g : Density m, EvenLaw g → cov g = 1 →
      distCube g < 1 / (64 * (m : ℝ)^2) → transportSq g ≤ C * phi m (distCube g)) :
    ∃ B : ℝ, 0 < B ∧ TransportBound B := by
  let a := max 1 c⁻¹
  have ha : 1 ≤ a := le_max_left _ _
  have ha' : 0 < a := by linarith
  refine ⟨C * a^2, by positivity, fun n hn f hf hi => ?_⟩
  constructor
  · intro hd
    exact (ht n hn f hf hi hd).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC.le (one_le_pow₀ ha)) (phi_nonnegative hn (distCube_nonneg _)))
  · intro hd
    have hg := ((hl n hn).1 f hf hd).2.1
    have hd₀ := distCube_nonneg f
    have hg₀ := (mul_nonneg hc.le hd₀).trans hg
    have hr : distCube f ≤ a * gap f :=
      ((le_inv_mul_iff₀ hc).mpr hg).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hg₀)
    have hphi := phi_mono n hn (show distCube f ∈ Ici 0 from hd₀)
      (show a * gap f ∈ Ici 0 from hd₀.trans hr) hr
    rw [mul_assoc]
    exact (ht n hn f hf hi (hd.trans (threshold_small hn))).trans
      (mul_le_mul_of_nonneg_left (hphi.trans (phi_scale n hn ha hg₀)) hC.le)

end Transport
end CubeLocal
