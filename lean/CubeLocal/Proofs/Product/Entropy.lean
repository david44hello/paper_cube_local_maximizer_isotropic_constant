-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.LogCost

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n} {P : Set (Space n)} {b : ℝ}

def R (f : Density n) (y : Space n) := V f (back f y) + p n * Real.log (a f y)

def dTerm (f : Density n) (y : Space n) :=
  a f y ^ (n+2) * Real.log (a f y ^ 2 * (B f / Z f))

def KL (f : Density n) := (∫ y, dTerm f y) / Z f

theorem B_pos (hn : 0 < n) (hf : EvenLaw f) : 0 < B f :=
  (Z_pos hf).trans_le (B_ge_Z hn hf)

theorem log_height_integrable (hn : 0 < n) (hf : EvenLaw f) :
    Integrable (fun y => a f y ^ (n+2) * Real.log (a f y)) := by
  have hm := a_measurable hn hf
  refine (a_mass hn hf).1.mono' (((hm.pow_const _).mul hm.log).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  have h := a_nonneg hn hf y
  have hu := a_le hn hf y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg h _),
    abs_of_nonpos (Real.log_nonpos h hu),pow_add,mul_assoc]
  apply mul_le_of_le_one_right (pow_nonneg h n)
  rcases h.eq_or_lt with hz|hz
  · simp [← hz]
  have he := log_tangent one_pos hz
  rw [Real.log_one,zero_sub] at he
  rw [sq,mul_assoc]
  exact (mul_le_of_le_one_right h (he.trans (by linarith))).trans hu

theorem dTerm_eq (hn : 0 < n) (hf : EvenLaw f) (y : Space n) :
    dTerm f y = 2*(a f y ^ (n+2)*Real.log (a f y)) +
      a f y ^ (n+2) * Real.log (B f/Z f) := by
  unfold dTerm
  rcases (a_nonneg hn hf y).eq_or_lt with h|h
  · simp [← h]
  rw [Real.log_mul (pow_ne_zero _ h.ne') (div_pos (B_pos hn hf) (Z_pos hf)).ne',Real.log_pow]
  push_cast
  ring

theorem dTerm_integrable (hn : 0 < n) (hf : EvenLaw f) : Integrable (dTerm f) := by
  rw [funext (dTerm_eq hn hf)]
  exact ((log_height_integrable hn hf).const_mul _).add ((height_integrable hn hf).mul_const _)

theorem V_back_integrable (hn : 0 < n) (hf : EvenLaw f) :
    Integrable (fun y => a f y ^ (n+2) * V f (back f y)) := by
  apply (radial_push_integrable hn hf (V_measurable hf)).mp
  simpa only [mul_comm] using Vw_integrable hf

theorem R_integrable (hn : 0 < n) (hf : EvenLaw f) :
    Integrable (fun y => a f y ^ (n+2) * R f y) := by
  simp only [R,mul_add,mul_left_comm _ (p n)]
  exact (V_back_integrable hn hf).add ((log_height_integrable hn hf).const_mul _)

/-- Height entropy identity in unnormalized mass. -/
theorem height_entropy (hn : 0 < n) (hf : EvenLaw f) :
    (∫ y, a f y ^ (n+2) * R f y) = Z f * Δ f + p n / 2 * (∫ y, dTerm f y) := by
  have he : (∫ y, a f y ^ (n+2) * V f (back f y)) = (∫ x, V f x * f x) * Z f := by
    rw [← radial_push hn hf (V_measurable hf), ← Vw_mass]
    simp_rw [mul_comm (w f _)]
  have hd : (∫ y, dTerm f y) = 2 * (∫ y, a f y ^ (n+2)*Real.log (a f y)) +
      Z f * Real.log (B f/Z f) := by
    simp_rw [dTerm_eq hn hf]
    rw [integral_add ((log_height_integrable hn hf).const_mul _)
      ((height_integrable hn hf).mul_const _), integral_const_mul,integral_mul_const,height_mass hn hf]
  simp only [R, mul_add (a f _ ^ _) (V f _), mul_left_comm (a f _ ^ _) (p n)]
  rw [integral_add (V_back_integrable hn hf) ((log_height_integrable hn hf).const_mul _),
    integral_const_mul,he,hd,Δ]
  ring

theorem R_nonneg (hn : 0 < n) (hf : EvenLaw f) {y : Space n}
    (ha : 0 < a f y) (hw : 0 < w f (back f y)) : 0 ≤ R f y := by
  have hu := Real.log_le_log hw (w_back hn hf ha)
  rw [Real.log_pow] at hu
  push_cast at hu
  rw [R,V,p_eq]
  linarith

theorem entropy_scalar {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hb : 0 < b) (n : ℕ) :
    x^(n+2) * Real.log (x^2*r) ≤
      x^(n+2)*(b^2*r) - x^n*b^2 + x^n*((x^2-b^2)^2/b^2) := by
  have he : x^2*r = (b^2*r)*(x^2/b^2) := by field_simp
  have hlog : Real.log (x^2*r) ≤ (b^2*r-1) + (x^2/b^2-1) := by
    rw [he, Real.log_mul (by positivity) (by positivity)]
    exact add_le_add (Real.log_le_sub_one_of_pos (by positivity))
      (Real.log_le_sub_one_of_pos (by positivity))
  apply (mul_le_mul_of_nonneg_left hlog (pow_nonneg hx.le (n+2))).trans
  apply le_of_eq
  rw [pow_add]
  field_simp
  ring

theorem entropy_point (hn : 2 ≤ n) (hf : EvenLaw f) (P : Set (Space n))
    (hl : lo n ≤ b) (hu : b ≤ hi n) (y : Space n) :
    (n:ℝ)^2 * dTerm f y ≤ (n:ℝ)^2 *
      (a f y ^ (n+2) * (b^2 * (B f/Z f)) - a f y ^ n * b^2) +
      5184 * (err f P b y + rootTail f y) := by
  have hn0 : 0 < n := by omega
  obtain ⟨h1,h2⟩ := b_pow hn hl hu (by omega : 1 ≤ 2*n+2)
  rw [pow_one] at h1 h2
  have ha := a_nonneg hn0 hf y
  rcases ha.eq_or_lt with hz|hz
  · simp only [dTerm,← hz,zero_pow hn0.ne',zero_pow (by omega : n+2 ≠ 0),
      zero_mul,sub_zero,mul_zero,zero_add]
    unfold err rootTail; positivity
  have hr := div_pos (B_pos hn0 hf) (Z_pos hf)
  have hx := entropy_scalar hz hr ((lo_pos hn).trans_le hl) n
  have hc := sq_log_control hz (a_le hn0 hf y) (by linarith : 1/2 ≤ b) (by linarith) n
  unfold dTerm
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left hc (pow_nonneg ha n), log_cost hn hf P hl hu y]

theorem entropy_bound (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) (hP : Body P)
    (hl : lo n ≤ b) (hu : b ≤ hi n) :
    (n:ℝ)^2 * (∫ y, dTerm f y) ≤ 51840 * E₀ f P b := by
  have hn0 : 0 < n := by omega
  have hi := (section_variation hn0 hf hP ((lo_pos hn).trans_le hl)).1
  have hi1 := (height_integrable hn0 hf).mul_const (b^2 * (B f/Z f))
  have hi2 := (a_mass hn0 hf).1.mul_const (b^2)
  have hrt := root_integrable hn hf hs
  have he := integral_mono ((dTerm_integrable hn0 hf).const_mul ((n:ℝ)^2))
    (((hi1.sub hi2).const_mul ((n:ℝ)^2)).add ((hi.add hrt).const_mul 5184))
    (entropy_point hn hf P hl hu)
  simp only [Pi.add_apply,Pi.sub_apply] at he
  erw [integral_const_mul,integral_add ((hi1.sub hi2).const_mul _) ((hi.add hrt).const_mul _),
    integral_const_mul,integral_const_mul,integral_sub hi1 hi2,integral_add hi hrt,
    integral_mul_const,integral_mul_const,height_mass hn0 hf,(a_mass hn0 hf).2] at he
  have hz := Z_pos hf
  have heq : Z f * (b^2 * (B f / Z f)) = B f * b^2 := by field_simp
  rw [heq,sub_self,mul_zero,zero_add] at he
  change _ ≤ 5184 * (E₀ f P b + _) at he
  linarith only [he,root_le_err hn hf hs hP hl hu]

theorem KL_bound (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) (hP : Body P)
    (hl : lo n ≤ b) (hu : b ≤ hi n) :
    Z f * KL f ≤ 51840 * E₀ f P b / (n:ℝ)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [KL,mul_div_cancel₀ _ (Z_pos hf).ne',le_div_iff₀ (by positivity),mul_comm]
  exact entropy_bound hn hf hs hP hl hu

theorem radial_error (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) (hP : Body P)
    (hl : lo n ≤ b) (hu : b ≤ hi n) :
    (∫ y, a f y ^ (n+2) * R f y) ≤ Z f * Δ f + 103680 * E₀ f P b / n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  rw [height_entropy (by omega) hf, p_eq]
  apply add_le_add_right
  have hk := KL_bound hn hf hs hP hl hu
  rw [KL, mul_div_cancel₀ _ (Z_pos hf).ne'] at hk
  have hE : 0 ≤ E₀ f P b := integral_nonneg fun _ => abs_nonneg _
  calc
    _ ≤ (2*(n:ℝ)+2)/2 * (51840 * E₀ f P b / (n:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ _ := by field_simp; nlinarith [mul_le_mul_of_nonneg_right hn' hE]

end Product
end CubeLocal
