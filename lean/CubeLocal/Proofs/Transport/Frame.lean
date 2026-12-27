-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Transport.Costs
public import CubeLocal.Proofs.FrameCov
public import CubeLocal.Proofs.Standard

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Transport
open Matrix
variable {n : ℕ} {f : Density n}

theorem frame_measurable (A : Frame n) : Measurable A :=
  A.continuous_of_finiteDimensional.measurable

theorem law_map (hf : EvenLaw f) (A : Frame n) :
    (law f).map A = law (reframe A f) := by
  have ha := frame_measurable A
  have hb := frame_measurable A.symm
  let F := fun x => ENNReal.ofReal (f (A.symm x))
  have hm : Measurable F := (hf.usc.measurable.comp hb).ennreal_ofReal
  have e : (fun x => ENNReal.ofReal (reframe A f x)) = ENNReal.ofReal |A.det.val|⁻¹ • F := by
    funext x
    exact ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))
  unfold law
  rw [e, withDensity_smul _ hm, ← withDensity_smul_measure, ← map_frame_volume A]
  ext s hs
  rw [Measure.map_apply ha hs, withDensity_apply _ (ha hs), withDensity_apply _ hs,
    setLIntegral_map hs hm ha]
  simp only [F, LinearEquiv.symm_apply_apply]

theorem unif_map (A : Frame n) {K : Set (Space n)} (hK : Body K) :
    (law (unif K)).map A = law (unif (A '' K)) := by
  rw [law_map hK.evenLaw, reframe_unif A K hK]

theorem law_back (hf : EvenLaw f) (A : Frame n) :
    (law (reframe A.symm f)).map A = law f := by
  rw [← law_map hf A.symm, Measure.map_map (frame_measurable A)
    (frame_measurable A.symm)]
  rw [show (A ∘ A.symm : Space n → Space n) = id by ext x; simp]
  exact Measure.map_id

theorem reference_eq (O : Frame n) : reference O = O '' stdCube n := by
  unfold reference stdCube dilate
  rw [image_image, image_image]
  apply Set.image_congr
  intro x _
  simp [stdFrame_apply]

theorem reference_map (O : Frame n) :
    (law (unif (cube n))).map (fun x => Real.sqrt 3 • O x) = law (unif (reference O)) :=
  (unif_map (O.trans (stdFrame n)) (cube_body n)).trans
    (by rw [show O.trans (stdFrame n) '' cube n = reference O by
          unfold reference dilate; rw [image_image]; rfl])

theorem ortho_matrix (O : Frame n)
    (ho : ∀ x y : Space n, O x ⬝ᵥ O y = x ⬝ᵥ y) :
    O.toLinearMap.toMatrix' * O.toLinearMap.toMatrix'ᵀ = 1 := by
  rw [mul_eq_one_comm]
  ext i j
  have he := ho (Pi.single i 1) (Pi.single j 1)
  change (O (Pi.single i 1)) ⬝ᵥ (O (Pi.single j 1)) = _
  rw [he]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

theorem reference_cov (O : Frame n)
    (ho : ∀ x y : Space n, O x ⬝ᵥ O y = x ⬝ᵥ y) :
    cov (unif (reference O)) = 1 := by
  rw [reference_eq, RadialGap.cov_image (stdCube_body n), stdCube_cov, Matrix.mul_one,
    ortho_matrix O ho]

end Transport
end CubeLocal
