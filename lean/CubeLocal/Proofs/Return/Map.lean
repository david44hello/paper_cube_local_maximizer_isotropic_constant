-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Return.Inversion
public import CubeLocal.Proofs.Return.Moments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace CubeLocal
namespace Return

variable {n : ℕ} {f : Density n} {δ : ℝ}

/-- The second input is an independent uniform point. It is used only past
the outer boundary of the shell, where inversion would lose density control. -/
def send (p : Space n × Space n) : Space n :=
  if p.1 ∈ cube n then p.1 else if p.1 ∈ shell n then invert p.1 else p.2

def graph (p : Space n × Space n) := (p.1, send p)
def joint (f : Density n) := (law f).prod (Heat.U n)
def target (f : Density n) := (joint f).map send

theorem send_meas (n : ℕ) : Measurable (send (n := n)) :=
  Measurable.ite (measurable_fst (cube_measurable n)) measurable_fst
    (Measurable.ite (measurable_fst (measurable_shell n)) ((invert_meas n).comp measurable_fst)
      measurable_snd)

theorem graph_meas (n : ℕ) : Measurable (graph (n := n)) :=
  measurable_fst.prodMk (send_meas n)

theorem joint_fst (f : Density n) : (joint f).map Prod.fst = law f := by
  rw [joint, Measure.map_fst_prod, measure_univ, one_smul]

theorem target_prob (hf : EvenLaw f) : IsProbabilityMeasure (target f) := by
  let : IsProbabilityMeasure (law f) := law_prob hf
  unfold target joint
  exact (Measure.isProbabilityMeasure_map_iff (send_meas n).aemeasurable).mpr inferInstance

theorem cost_nonneg (p : Space n × Space n) : 0 ≤ cost p := by
  unfold cost sqNorm
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem cost_meas (n : ℕ) : Measurable (cost (n := n)) := by
  unfold cost sqNorm
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp (measurable_fst.sub measurable_snd)).pow_const _

theorem cost_le (x y : Space n) :
    cost (x, y) ≤ (n : ℝ) * ‖x - y‖ ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin n, ‖x - y‖ ^ 2 := by
      unfold cost sqNorm
      refine Finset.sum_le_sum fun i _ => ?_
      change (x - y) i ^ 2 ≤ ‖x - y‖ ^ 2
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) _
    _ = _ := by simp

theorem invert_distance {x : Space n} (hx : 1 < ‖x‖) :
    ‖x - invert x‖ ≤ 2 * excess x := by
  have h0 := zero_lt_one.trans hx
  have hl := inv_le_one_of_one_le₀ (one_le_pow₀ hx.le (n := 2))
  unfold invert
  have he : x - (‖x‖ ^ 2)⁻¹ • x = (1 - (‖x‖ ^ 2)⁻¹) • x := by
    rw [sub_smul, one_smul]
  rw [he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hl), excess,
    max_eq_left (sub_nonneg.mpr hx.le)]
  field_simp
  nlinarith [sq_nonneg (‖x‖ - 1), mul_nonneg h0.le (sq_nonneg (‖x‖ - 1))]

theorem far_distance (hn : 2 ≤ n) {x y : Space n} (hx : radius n < ‖x‖) (hy : y ∈ cube n) :
    ‖x - y‖ ≤ 3 * ((n : ℝ) * excess x) ^ 2 := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have he : excess x = ‖x‖ - 1 :=
    max_eq_left (sub_nonneg.mpr ((radius_ge n).trans hx.le))
  have h₁ : 1 ≤ (n : ℝ) * excess x := by
    rw [mul_comm, ← div_le_iff₀ hn0, he]
    unfold radius at hx
    linarith
  have hu := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) (excess_nonneg x)
  refine (norm_sub_le _ _).trans ?_
  nlinarith only [h₁, he, hu, (cube_iff_norm y).mp hy,
    mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans h₁)]

/-- The far region costs at most a fourth-power penalty on the overshoot. -/
theorem graph_cost (hn : 2 ≤ n) (p : Space n × Space n) (hy : p.2 ∈ cube n) :
    cost (graph p) ≤ budget p.1 := by
  have he := excess_nonneg p.1
  unfold graph send budget
  split_ifs with hc hs
  · simp only [cost, sqNorm, sub_self, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  · refine (cost_le _ _).trans ?_
    calc
      _ ≤ (n : ℝ) * (2 * excess p.1) ^ 2 := by
        gcongr
        exact invert_distance hs.1
      _ = 4 * (n : ℝ) * excess p.1 ^ 2 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h1 := lt_of_not_ge (mt (cube_iff_norm _).mpr hc)
    have hr : radius n < ‖p.1‖ := lt_of_not_ge fun h => hs ⟨h1, h⟩
    refine (cost_le _ _).trans ?_
    calc
      _ ≤ (n : ℝ) * (3 * ((n : ℝ) * excess p.1)^2)^2 := by
        gcongr
        exact far_distance hn hr hy
      _ = 9 * (n : ℝ)^5 * excess p.1 ^ 4 := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem w2_le {g : Density n} {μ : Measure (Space n × Space n)}
    (h₁ : μ.map Prod.fst = law f) (h₂ : μ.map Prod.snd = law g) (hi : Integrable cost μ) :
    w2sq f g ≤ ∫ p, cost p ∂μ := by
  unfold w2sq
  apply csInf_le _ (show ∃ ν : Measure (Space n × Space n), ν.map Prod.fst = law f ∧
    ν.map Prod.snd = law g ∧ Integrable cost ν ∧ (∫ p, cost p ∂μ) = ∫ p, cost p ∂ν from
      ⟨μ, h₁, h₂, hi, rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨ν, _, _, _, rfl⟩
  exact integral_nonneg cost_nonneg

/-- The cost bound uses the actual graph over the independent product, with its
first marginal exactly the original law. -/
theorem Data.cost_witness (D : Data f δ) {z : Density n} (hz : law z = target f) :
    ∃ μ : Measure (Space n × Space n), μ.map Prod.fst = law f ∧ μ.map Prod.snd = law z ∧
      Integrable cost μ ∧ (∫ p, cost p ∂μ) ≤ 23 * δ ^ 2 := by
  let : IsProbabilityMeasure (law f) := law_prob D.hf
  have hF : ((joint f).map graph).map Prod.fst = law f := by
    rw [Measure.map_map measurable_fst (graph_meas n)]
    exact joint_fst f
  have hS : ((joint f).map graph).map Prod.snd = law z := by
    rw [Measure.map_map measurable_snd (graph_meas n), hz]
    rfl
  have hU : ∀ᵐ p ∂joint f, p.2 ∈ cube n := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    rw [joint, Measure.map_snd_prod, measure_univ, one_smul]
    exact Heat.ae_cube n
  obtain ⟨hi, hb⟩ := D.budget_bound
  rw [← joint_fst f] at hi hb
  have hi' := hi.comp_measurable measurable_fst
  rw [integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable] at hb
  have hle : ∀ᵐ p ∂joint f, cost (graph p) ≤ budget p.1 := hU.mono fun p hp => graph_cost D.dim p hp
  have hc : Integrable (cost ∘ graph) (joint f) := by
    refine hi'.mono' ((cost_meas n).comp (graph_meas n)).aestronglyMeasurable ?_
    filter_upwards [hle] with p hp
    rwa [Function.comp_apply, Real.norm_of_nonneg (cost_nonneg _)]
  have hc' := (integrable_map_measure (cost_meas n).aestronglyMeasurable
    (graph_meas n).aemeasurable).mpr hc
  refine ⟨(joint f).map graph, hF, hS, hc', ?_⟩
  rw [integral_map (graph_meas n).aemeasurable (cost_meas n).aestronglyMeasurable]
  exact (integral_mono_ae hc hi' hle).trans hb

theorem Data.cost_bound (D : Data f δ) {z : Density n} (hz : law z = target f) :
    w2sq f z ≤ 23 * δ ^ 2 := by
  obtain ⟨μ, hF, hS, hi, hb⟩ := D.cost_witness hz
  exact (w2_le hF hS hi).trans hb

end Return
end CubeLocal
