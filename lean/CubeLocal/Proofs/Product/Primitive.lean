-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Variation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f h : Density n} {M : ℝ}

/-- Primitive in the vertical radius, for a bounded test h. -/
def J (h : Density n) (x : Space n) (u : ℝ) :=
  ∫ t in (0:ℝ)..u, t^(n+1) * h (t⁻¹ • x)

def κ (n : ℕ) : ℝ := n * volume.real (Metric.ball (0:Space n) 1)

theorem κ_pos (hn : 0 < n) : 0 < κ n := by
  apply mul_pos (by positivity)
  exact ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    Metric.isBounded_ball.measure_lt_top.ne

theorem band_integral (hn : 0 < n) (h : Density n) (x : Space n) {u : ℝ} (hu : 0 ≤ u) :
    (∫ z in band n u, ‖z‖^2 * h (‖z‖⁻¹ • x)) = κ n * J h x u := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let g := fun r : ℝ => (Iic u).indicator (fun t => t^2*h (t⁻¹ • x)) r
  have he := integral_fun_norm_addHaar (volume : Measure (Space n)) g
  have hx (z : Space n) : g ‖z‖ =
      (band n u).indicator (fun t => ‖t‖^2*h (‖t‖⁻¹ • x)) z := by
    by_cases hz : ‖z‖ ≤ u <;> simp [g,band,hz]
  simp_rw [hx] at he
  rw [integral_indicator (by rw [band_eq hu];exact (scaled_compact _ _).measurableSet),
    show Module.finrank ℝ (Space n) = n by simp [Space], smul_eq_mul, nsmul_eq_mul] at he
  rw [he,κ,mul_assoc]
  congr 2
  unfold J
  rw [intervalIntegral.integral_of_le hu, ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  by_cases hr : r ≤ u
  · simp only [g,indicator_of_mem (mem_Iic.mpr hr),smul_eq_mul,← mul_assoc,← pow_add,
      show n-1+2 = n+1 by omega]
  · simp [g,hr]

theorem pair_slices (hn : 0 < n) {g : Density (n+n)} (hg : Integrable g)
    {F : Density n} (he : ∀ x, (∫ z, g (pair x z)) = κ n * F x) :
    Integrable F ∧ (∫ v, g v) = κ n * ∫ x, F x := by
  have hi : Integrable (fun u : Space n × Space n => g (pair u.1 u.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa [Function.comp_def] using (preserve n).integrable_comp_of_integrable hg
  have h1 := hi.integral_prod_left
  simp only [he] at h1
  constructor
  · simpa only [inv_mul_cancel_left₀ (κ_pos hn).ne'] using h1.const_mul (κ n)⁻¹
  · rw [integral_pair,Measure.volume_eq_prod, integral_prod _ hi]
    simp only [he,integral_const_mul]

/-- Degree two in the joint variables. Its horizontal argument is
invariant under common dilation. -/
def test (h : Density n) (v : Double n) := ‖right v‖^2 * h (‖right v‖⁻¹ • left v)

theorem test_meas (hm : Measurable h) : Measurable (test h) :=
  (continuous_right.measurable.norm.pow_const _).mul
    (hm.comp (continuous_right.measurable.norm.inv.smul continuous_left.measurable))

theorem test_hom (h : Density n) (t : ℝ) (ht : 0 < t) (v : Double n) :
    test h (t • v) = t^2 * test h v := by
  rw [test,test,right_smul,left_smul,norm_smul,Real.norm_of_nonneg ht.le,
    mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one,mul_pow,mul_assoc]

theorem test_integrable (hf : EvenLaw f) (hm : Measurable h) (hb : ∀ x, |h x| ≤ M) :
    Integrable (fun v => test h v * w (Y f) v) := by
  have hm0 := (abs_nonneg _).trans (hb 0)
  apply ((norm_sq_integrable (Y_law hf)).const_mul M).mono'
    (((test_meas hm).mul (w_measurable (Y_law hf))).aestronglyMeasurable)
  filter_upwards with v
  have hle : ‖right v‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => norm_le_pi_norm v (Fin.natAdd n i))
  change ‖test h v * w (Y f) v‖ ≤ M * (‖v‖^2 * w (Y f) v)
  rw [Real.norm_eq_abs, test, abs_mul,abs_of_nonneg (w_nonneg (Y_law hf) _),abs_mul,
    abs_of_nonneg (sq_nonneg _),← mul_assoc,mul_comm M]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hle _) (hb _) (abs_nonneg _) (sq_nonneg _))
    (w_nonneg (Y_law hf) _)

theorem primitive_identity (hn : 0 < n) (hf : EvenLaw f) (hm : Measurable h)
    (hb : ∀ x, |h x| ≤ M) :
    Integrable (fun y => J h y (a f y)) ∧ Integrable (fun x => w f x * J h x 1) ∧
      (∫ y, J h y (a f y)) = ∫ x, w f x * J h x 1 := by
  have hi := test_integrable hf hm hb
  have hQ := Y_law hf
  have hN : 0 < n+n := by omega
  have hL := BallMoment.measurableSet hQ
  have h1 := (integrable_indicator_iff hL).mpr
    (integrableOn_homogeneous hN hQ (test_meas hm) (test_hom h) hi)
  have he (y : Space n) : (∫ z, (L (Y f)).indicator (test h) (pair y z)) = κ n * J h y (a f y) := by
    rw [← band_integral hn h y (a_nonneg hn hf _), ← integral_indicator
      (by rw [band_eq (a_nonneg hn hf y)];exact (scaled_compact _ _).measurableSet)]
    apply integral_congr_ae
    filter_upwards [slice_Y hn hf y] with z hz
    change pair y z ∈ L (Y f) ↔ z ∈ band n (a f y) at hz
    by_cases hy : z ∈ band n (a f y)
    · simp [hy,hz.mpr hy,test]
    · simp [hy,mt hz.mp hy]
  have he' (x : Space n) : (∫ z, test h (pair x z) * w (Y f) (pair x z)) =
      κ n * (w f x * J h x 1) := by
    rw [mul_left_comm,← band_integral hn h x zero_le_one,← integral_const_mul,
      ← integral_indicator (by rw [band_eq zero_le_one];exact (scaled_compact _ _).measurableSet)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ cube n
    · have hh : z ∈ band n 1 := (cube_norm _).mp hz
      simp [test,w_Y_pair,hz,hh,mul_comm]
    · have hh : z ∉ band n 1 := mt (cube_norm _).mpr hz
      simp [w_Y_pair,hz,hh]
  obtain ⟨hl,hl'⟩ := pair_slices hn h1 (F := fun y => J h y (a f y)) he
  obtain ⟨hr,hr'⟩ := pair_slices hn hi (F := fun x => w f x * J h x 1) he'
  refine ⟨hl,hr,mul_left_cancel₀ (κ_pos hn).ne' ?_⟩
  rw [← hl',← hr',integral_indicator hL]
  exact integral_homogeneous hN hQ (test_meas hm) (test_hom h) hi

end Product
end CubeLocal
