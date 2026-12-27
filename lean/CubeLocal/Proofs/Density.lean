-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Basic
public import CubeLocal.Proofs.Upper
public import CubeLocal.Proofs.Body

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ} {f : Density n}

/-- The fitted comparison for a law whose given coordinates are already normalized. -/
def ProductEstimate (C : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ f : Density n, EvenLaw f → Product.Levels f →
    ∃ B : Frame n, tv f (unif (B '' cube n)) ≤ C * gap f

theorem gap_of_uniformImage (hf : EvenLaw f) (hu : uniformImage f) : gap f = 0 := by
  obtain ⟨A, hA⟩ := hu
  let K := A '' cube n
  have he : entropy f = entropy (unif K) := by
    unfold entropy
    congr 1
    apply integral_congr_ae
    filter_upwards [hA] with x hx
    rw [hx]
  have hc : cov f = cov (unif K) := by
    ext i j
    apply integral_congr_ae
    filter_upwards [hA] with x hx
    rw [hx]
  have hz : gap (unif K) = 0 :=
    (RadialGap.gap_image (cube_body n) A).trans (gap_cube n)
  simpa only [gap, he, hc] using hz

theorem transfer_product {C : ℝ} (hp : ProductEstimate C) (hn : 2 ≤ n)
    (hf : EvenLaw f) (hl : twoLevels f) :
    ∃ P : Frame n, tv f (unif (P '' cube n)) ≤ C * gap f := by
  obtain ⟨A, hi, hm, ho⟩ := hl
  have hlevels : Product.Levels (reframe A f) := by
    unfold Product.Levels
    simp only [reframe_level]
    exact ⟨hi, hm, ho⟩
  obtain ⟨B, hb⟩ := hp n hn _ (reframe_law A hf) hlevels
  let P := B.trans A.symm
  have hP : A '' (P '' cube n) = B '' cube n := by
    rw [image_image]
    simp [P]
  have ht := reframe_tv A f (unif (P '' cube n))
  rw [reframe_unif _ _ (frame_cube P), hP] at ht
  rw [gap_reframe A hf] at hb
  exact ⟨P, ht.symm.trans_le hb⟩

theorem density_of_product {C : ℝ} (hc : 0 < C) (hp : ProductEstimate C) :
    DensityBound C⁻¹ := by
  intro n hn f hf hl
  obtain ⟨P,hP⟩ := transfer_product hp hn hf hl
  refine ⟨(inv_mul_le_iff₀ hc).mpr ((distCube_le _ _).trans hP), ?_⟩
  refine ⟨fun hz => ?_, gap_of_uniformImage hf⟩
  rw [hz, mul_zero] at hP
  exact ⟨P, (tv_zero_iff hf.mass (frame_cube P).evenLaw.mass).mp
    (le_antisymm hP (tv_nonneg _ _))⟩

end CubeLocal
