-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Return.Basic
public import CubeLocal.Radial.TauCeti.MeasureTheory.Constructions.HaarToSphere

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Return

variable {n : ℕ} {f : Density n} {δ : ℝ}

def radius (n : ℕ) : ℝ := 1 + 1 / (n : ℝ)
def jac (n : ℕ) : ℝ := radius n ^ (2 * n)
def shell (n : ℕ) : Set (Space n) := {x | 1 < ‖x‖ ∧ ‖x‖ ≤ radius n}
def invert (x : Space n) : Space n := (‖x‖ ^ 2)⁻¹ • x

theorem radius_ge (n : ℕ) : 1 ≤ radius n := le_add_of_nonneg_right (by positivity)

theorem jac_pos (n : ℕ) : 0 < jac n := pow_pos (zero_lt_one.trans_le (radius_ge n)) _

theorem measurable_shell (n : ℕ) : MeasurableSet (shell n) :=
  (measurable_id.norm measurableSet_Ioi).inter (measurable_id.norm measurableSet_Iic)

theorem invert_meas (n : ℕ) : Measurable (invert : Space n → Space n) :=
  (measurable_id.norm.pow_const (2 : ℕ)).inv.smul measurable_id

theorem invert_norm {x : Space n} (hx : 1 < ‖x‖) : ‖invert x‖ = ‖x‖⁻¹ := by
  have hp := one_pos.trans hx
  rw [invert, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem invert_inside {x : Space n} (hx : 1 < ‖x‖) : invert x ∈ cube n := by
  rw [cube_iff_norm, invert_norm hx]
  exact (inv_lt_one_of_one_lt₀ hx).le

theorem invert_ray {u : Space n} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    invert (r • u) = r⁻¹ • u := by
  rw [invert, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le, smul_smul]
  congr 1
  field_simp

private theorem power_change (hn : 0 < n) {r : ℝ} (hr : 0 < r) (hR : r ≤ radius n) :
    r ^ (n - 1) ≤ jac n * ((r ^ 2)⁻¹ * (r⁻¹) ^ (n - 1)) := by
  calc
    _ = r ^ (2 * n) * ((r ^ 2)⁻¹ * (r⁻¹) ^ (n - 1)) := by
      rw [show 2 * n = (n - 1) + (2 + (n - 1)) by omega, pow_add, pow_add, inv_pow,
        ← mul_inv, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hR _) (by positivity)

private theorem inv_substitution (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), g r) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((r ^ 2)⁻¹) * g r⁻¹ := by
  have hset : (fun r : ℝ => r⁻¹) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact inv_pos.mpr ht
    · exact fun hr => ⟨r⁻¹, inv_pos.mpr hr, inv_inv r⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun r : ℝ => r⁻¹) (f' := fun r : ℝ => -(r ^ 2)⁻¹) measurableSet_Ioi
    (fun r hr => (hasDerivAt_inv (mem_Ioi.mp hr).ne').hasDerivWithinAt)
    (fun _ _ _ _ he => inv_injective he) g
  rw [hset] at h
  simpa only [abs_neg, abs_inv, abs_of_nonneg (sq_nonneg (_ : ℝ))] using h

private theorem shell_ray (hn : 0 < n) (S : Set (Space n)) {u : Space n} (hu : ‖u‖ = 1) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
      (invert ⁻¹' S ∩ shell n).indicator (fun _ => (1 : ℝ≥0∞)) (r • u)) ≤
    ENNReal.ofReal (jac n) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
      (S ∩ cube n).indicator (fun _ => (1 : ℝ≥0∞)) (r • u) := by
  rw [inv_substitution (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) *
      (S ∩ cube n).indicator (fun _ => (1 : ℝ≥0∞)) (r • u)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  have h0 := mem_Ioi.mp hr
  by_cases hm : r • u ∈ invert ⁻¹' S ∩ shell n
  · have hmem : r⁻¹ • u ∈ S ∩ cube n := by
      rw [← invert_ray hu h0]
      exact ⟨hm.1, invert_inside hm.2.1⟩
    have hR := hm.2.2
    rw [norm_smul, Real.norm_of_nonneg h0.le, hu, mul_one] at hR
    rw [indicator_of_mem hm, indicator_of_mem hmem, mul_one, mul_one,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
      ← ENNReal.ofReal_mul (jac_pos n).le]
    exact ENNReal.ofReal_le_ofReal (power_change hn h0 hR)
  · rw [indicator_of_notMem hm, mul_zero]
    exact bot_le

/-- Jacobian control for radial inversion in the sup norm. No differentiability
of that norm at ties is needed, since only the scalar radial variable changes. -/
theorem shell_volume (hn : 0 < n) {S : Set (Space n)} (hS : MeasurableSet S) :
    volume (invert ⁻¹' S ∩ shell n) ≤ ENNReal.ofReal (jac n) * volume (S ∩ cube n) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ha := ((invert_meas n) hS).inter (measurable_shell n)
  have hb := hS.inter (cube_measurable n)
  have he (A : Set (Space n)) (hm : MeasurableSet A) :
      volume A = ∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    rw [lintegral_indicator hm, setLIntegral_const, one_mul]
  rw [he _ ha, he _ hb, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (measurable_const.indicator ha),
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (measurable_const.indicator hb),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Module.finrank_fin_fun]
  refine lintegral_mono fun u => shell_ray hn S ?_
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

end Return
end CubeLocal
