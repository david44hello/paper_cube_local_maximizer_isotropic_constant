-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Neumann.Dynamic
public import CubeLocal.Proofs.Neumann.Flux

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology InnerProductSpace
namespace CubeLocal
namespace Neumann
open Heat

variable {n : ℕ} {g f : Density n} {δ B s : ℝ}

/-- The reparametrized linear interpolation, with zero speed at the final time. -/
def phase (s : ℝ) : ℝ := 2 * s - s ^ 2

def speed (s : ℝ) : ℝ := 2 * (1 - s)

theorem phase_deriv (s : ℝ) : HasDerivAt phase (speed s) s := by
  unfold phase speed
  convert ((hasDerivAt_id' s).const_mul 2).sub ((hasDerivAt_id' s).pow 2) using 1
  norm_num
  ring

/-- A Borel version with the pointwise lower bound needed even on exceptional sets. -/
def rep (hg : Integrable g (U n)) (x : Space n) : ℝ :=
  max (-1) (hg.aestronglyMeasurable.mk g x)

theorem measurable_rep (hg : Integrable g (U n)) : Measurable (rep hg) :=
  measurable_const.max hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable

theorem rep_ae (hg : Integrable g (U n)) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x) :
    rep hg =ᵐ[U n] g := by
  filter_upwards [hpos, hg.aestronglyMeasurable.ae_eq_mk] with x hx he
  rw [rep, ← he, max_eq_right (by linarith : -1 ≤ g x)]

def rho (hg : Integrable g (U n)) : Curve n := fun s x => 1 + phase s * rep hg x

def flux (g : Density n) : Flux n := fun s x => speed s • field g x

def velocity (hg : Integrable g (U n)) : Flux n :=
  fun s x => (rho hg s x)⁻¹ • flux g s x

theorem rho_measurable (hg : Integrable g (U n)) : Measurable (Function.uncurry (rho hg)) := by
  have hm := measurable_rep hg
  unfold Function.uncurry rho phase
  fun_prop

theorem flux_measurable (g : Density n) : Measurable (Function.uncurry (flux g)) := by
  have hm := (Lp.stronglyMeasurable (field g)).measurable
  unfold Function.uncurry flux speed
  fun_prop

theorem velocity_measurable (hg : Integrable g (U n)) :
    Measurable (Function.uncurry (velocity hg)) :=
  (rho_measurable hg).inv.smul (flux_measurable g)

theorem rho_lower (hg : Integrable g (U n)) (hs : s ∈ Icc (0 : ℝ) 1) (x : Space n) :
    (1 - s) ^ 2 ≤ rho hg s x := by
  have hr : -1 ≤ rep hg x := le_max_left ..
  have hp : 0 ≤ phase s := by
    unfold phase
    nlinarith [hs.1, hs.2]
  have he : (1 - s) ^ 2 = 1 + phase s * (-1) := by unfold phase; ring
  rw [he, rho]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hr hp) _

theorem rho_nonneg (hg : Integrable g (U n)) (hs : s ∈ Icc (0 : ℝ) 1) (x : Space n) :
    0 ≤ rho hg s x := (sq_nonneg _).trans (rho_lower hg hs x)

theorem rho_pos (hg : Integrable g (U n)) (hs : s ∈ Ico (0 : ℝ) 1) (x : Space n) :
    0 < rho hg s x :=
  (sq_pos_of_pos (sub_pos.mpr hs.2)).trans_le (rho_lower hg ⟨hs.1, hs.2.le⟩ x)

theorem vacuum (hg : Integrable g (U n)) (hs : s ∈ Icc (0 : ℝ) 1)
    (x : Space n) (hx : rho hg s x = 0) : flux g s x = 0 := by
  rcases hs.2.eq_or_lt with rfl | ht
  · simp [flux, speed]
  · exact ((rho_pos hg ⟨hs.1, ht⟩ x).ne' hx).elim

theorem rho_velocity (hg : Integrable g (U n)) (hs : s ∈ Icc (0 : ℝ) 1) (x : Space n) :
    rho hg s x • velocity hg s x = flux g s x := by
  by_cases hv : rho hg s x = 0
  · rw [hv, zero_smul, vacuum hg hs x hv]
  rw [velocity, smul_smul, mul_inv_cancel₀ hv, one_smul]

theorem moment (hg : Integrable g (U n)) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x)
    (hf : Continuous f) (s : ℝ) :
    (∫ x, f x * rho hg s x ∂U n) =
      (∫ x, f x ∂U n) + phase s * ∫ x, f x * g x ∂U n := by
  have hi := continuous_integrable_U hf
  obtain ⟨C, hC⟩ := (cube_body n).compact.exists_bound_of_continuousOn hf.continuousOn
  have hb : ∀ᵐ x ∂U n, ‖f x‖ ≤ C := (ae_cube n).mono fun x hx => hC x hx
  have hj := hg.bdd_mul hi.aestronglyMeasurable hb
  rw [← integral_const_mul, ← integral_add hi (hj.const_mul (phase s))]
  refine integral_congr_ae ?_
  filter_upwards [rep_ae hg hpos] with x hx
  rw [rho, hx]
  ring

theorem rho_mass (h : Data g δ B) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x) (s : ℝ) :
    (∫ x, rho h.integrable s x ∂U n) = 1 := by
  simpa [h.mean] using moment h.integrable hpos (continuous_const (y := (1 : ℝ))) s

theorem flux_test_integrable (g : Density n) (hf : ContDiff ℝ 1 f) (s : ℝ) :
    Integrable (fun x => ⟪flux g s x, grad f x⟫_ℝ) (U n) := by
  have hi := (L2.integrable_inner (𝕜 := ℝ) (field g) (gradL2 f hf)).const_mul (speed s)
  apply hi.congr
  filter_upwards [gradL2_ae hf] with x hx
  rw [hx, flux, real_inner_smul_left]

theorem flux_test (h : Data g δ B) (hf : ContDiff ℝ 1 f) (s : ℝ) :
    (∫ x, ⟪flux g s x, grad f x⟫_ℝ ∂U n) = speed s * ∫ x, f x * g x ∂U n := by
  simp_rw [flux, real_inner_smul_left, integral_const_mul, weak_neumann h hf]

/-- The weak equation holds up to and including the endpoint in time. -/
theorem continuity_equation (h : Data g δ B) (hpos : ∀ᵐ x ∂U n, 0 ≤ 1 + g x)
    (hf : ContDiff ℝ 1 f) (s : ℝ) :
    HasDerivAt (fun u => ∫ x, f x * rho h.integrable u x ∂U n)
      (∫ x, ⟪flux g s x, grad f x⟫_ℝ ∂U n) s := by
  simp_rw [moment h.integrable hpos hf.continuous, flux_test h hf]
  exact ((phase_deriv s).mul_const _).const_add _

end Neumann
end CubeLocal
