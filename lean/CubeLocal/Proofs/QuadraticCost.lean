-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

open Matrix
theorem orthogonal_cost_bound {n : ℕ} (S : Mat n) (hs : S.PosSemidef)
    (μ : Measure (Space n × Space n))
    (hx : ∀ i j : Fin n, Integrable (fun p => p.1 i * p.1 j) μ ∧
      (∫ p, p.1 i * p.1 j ∂μ) = (1 : Mat n) i j)
    (hy : ∀ i j : Fin n, Integrable (fun p => p.2 i * p.2 j) μ ∧
      (∫ p, p.2 i * p.2 j ∂μ) = (1 : Mat n) i j)
    (hxy : ∀ i j : Fin n, Integrable (fun p => p.1 i * p.2 j) μ) :
    (∫ p, sqNorm (p.1 - p.2) ∂μ) ≤
      4 * ∫ p, sqNorm (S.mulVec p.1 - p.2) ∂μ := by
  have integrable_sum : ∀ {ι : Type} (s : Finset ι) {f : ι → Space n × Space n → ℝ},
      (∀ i ∈ s, Integrable (f i) μ) → Integrable (fun p => ∑ i ∈ s, f i p) μ := by
    intro ι s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a s ha ih =>
      intro hf
      have hfun : (fun p => ∑ i ∈ insert a s, f i p) = fun p => f a p + ∑ i ∈ s, f i p := by
        funext p
        exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have integral_sum : ∀ {ι : Type} (s : Finset ι) {f : ι → Space n × Space n → ℝ},
      (∀ i ∈ s, Integrable (f i) μ) →
      (∫ p, ∑ i ∈ s, f i p ∂μ) = ∑ i ∈ s, ∫ p, f i p ∂μ := by
    intro ι s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a s ha ih =>
      intro hf
      have hfun : (fun p => ∑ i ∈ insert a s, f i p) = fun p => f a p + ∑ i ∈ s, f i p := by
        funext p
        exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha,
        integral_add (hf a (Finset.mem_insert_self a s))
          (integrable_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
  obtain ⟨hH, hpos⟩ := hs
  have hH' : S.conjTranspose = S := hH
  have hS : ∀ i j : Fin n, S j i = S i j := fun i j => by
    simpa using congr_fun (congr_fun hH' i) j
  let q : Space n → ℝ := fun v => ∑ i : Fin n, ∑ j : Fin n, S i j * (v i * v j)
  have hq_nonneg : ∀ v : Space n, 0 ≤ q v := by
    intro v
    obtain ⟨x, hx_eq⟩ : ∃ x : Fin n →₀ ℝ, x = Finsupp.equivFunOnFinite.symm v := ⟨_, rfl⟩
    have hx_apply : ∀ i : Fin n, x i = v i := fun i => by
      rw [hx_eq]
      exact congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply v) i
    have hx_zero : ∀ i : Fin n, i ∉ x.support → x i = 0 := fun i hi => by
      by_contra h
      exact hi (Finsupp.mem_support_iff.mpr h)
    have hx0 := hpos x
    try simp [Finsupp.sum, Finset.mul_sum, Finset.sum_mul, mul_assoc] at hx0
    have hsum_eq : (∑ i ∈ x.support, ∑ j ∈ x.support, x i * (S i j * x j)) = q v := by
      calc
        (∑ i ∈ x.support, ∑ j ∈ x.support, x i * (S i j * x j))
            = ∑ i ∈ x.support, ∑ j : Fin n, x i * (S i j * x j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
              rw [hx_zero j hj, mul_zero, mul_zero]
        _ = ∑ i : Fin n, ∑ j : Fin n, x i * (S i j * x j) := by
              refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
              simp [hx_zero i hi]
        _ = q v := by
              dsimp only [q]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hx_apply i, hx_apply j]
              ring
    rwa [hsum_eq] at hx0
  have hsq_sub : ∀ u v : Space n,
      sqNorm (u - v) = sqNorm u - 2 * (∑ i : Fin n, u i * v i) + sqNorm v := by
    intro u v
    simp only [sqNorm, Pi.sub_apply]
    calc
      ∑ i : Fin n, (u i - v i) ^ 2
          = ∑ i : Fin n, ((u i) ^ 2 - 2 * (u i * v i) + (v i) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = (∑ i : Fin n, (u i) ^ 2) - 2 * (∑ i : Fin n, u i * v i) +
            ∑ i : Fin n, (v i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hqx : ∀ x : Space n, (∑ i : Fin n, S.mulVec x i * x i) = q x := by
    intro x
    dsimp only [q]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hq_sub : ∀ x y : Space n,
      q (x - y) = q x + q y - 2 * ∑ i : Fin n, S.mulVec x i * y i := by
    intro x y
    have hsym : (∑ i : Fin n, ∑ j : Fin n, S i j * (x i * y j)) =
        ∑ i : Fin n, ∑ j : Fin n, S i j * (y i * x j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hS i j]
      ring
    have hmul : (∑ i : Fin n, S.mulVec x i * y i) =
        ∑ i : Fin n, ∑ j : Fin n, S i j * (y i * x j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hexp : q (x - y) =
        (∑ i : Fin n, ∑ j : Fin n, S i j * (x i * x j)) -
        (∑ i : Fin n, ∑ j : Fin n, S i j * (x i * y j)) -
        (∑ i : Fin n, ∑ j : Fin n, S i j * (y i * x j)) +
        (∑ i : Fin n, ∑ j : Fin n, S i j * (y i * y j)) := by
      calc
        q (x - y) = ∑ i : Fin n, ∑ j : Fin n,
            (S i j * (x i * x j) - S i j * (x i * y j) -
             S i j * (y i * x j) + S i j * (y i * y j)) := by
          dsimp only [q]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.sub_apply]
          ring
        _ = ∑ i : Fin n,
            ((∑ j : Fin n, S i j * (x i * x j)) -
             (∑ j : Fin n, S i j * (x i * y j)) -
             (∑ j : Fin n, S i j * (y i * x j)) +
             (∑ j : Fin n, S i j * (y i * y j))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : Fin n, ∑ j : Fin n, S i j * (x i * x j)) -
            (∑ i : Fin n, ∑ j : Fin n, S i j * (x i * y j)) -
            (∑ i : Fin n, ∑ j : Fin n, S i j * (y i * x j)) +
            (∑ i : Fin n, ∑ j : Fin n, S i j * (y i * y j)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    dsimp only [q] at hexp ⊢
    linarith
  have hid : ∀ x y : Space n,
      sqNorm (S.mulVec x - y) =
        sqNorm (S.mulVec x - x) + q (x - y) + (sqNorm y - sqNorm x) + (q x - q y) := by
    intro x y
    have h1 := hsq_sub (S.mulVec x) y
    have h2 := hsq_sub (S.mulVec x) x
    have h3 := hq_sub x y
    have h4 := hqx x
    linarith
  have htri : ∀ x y : Space n,
      sqNorm (x - y) ≤ 2 * sqNorm (S.mulVec x - x) + 2 * sqNorm (S.mulVec x - y) := by
    intro x y
    simp only [sqNorm, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ (2 * S.mulVec x i - x i - y i) ^ 2 := sq_nonneg _
    have halg : 2 * (S.mulVec x i - x i) ^ 2 + 2 * (S.mulVec x i - y i) ^ 2 -
        (x i - y i) ^ 2 = (2 * S.mulVec x i - x i - y i) ^ 2 := by ring
    linarith
  have hint_sqx : Integrable (fun p : Space n × Space n => sqNorm p.1) μ := by
    have h : (fun p : Space n × Space n => sqNorm p.1) =
        fun p => ∑ i : Fin n, p.1 i * p.1 i := by
      funext p
      simp only [sqNorm, sq]
    rw [h]
    exact integrable_sum Finset.univ fun i _ => (hx i i).1
  have hint_sqy : Integrable (fun p : Space n × Space n => sqNorm p.2) μ := by
    have h : (fun p : Space n × Space n => sqNorm p.2) =
        fun p => ∑ i : Fin n, p.2 i * p.2 i := by
      funext p
      simp only [sqNorm, sq]
    rw [h]
    exact integrable_sum Finset.univ fun i _ => (hy i i).1
  have hint_qx : Integrable (fun p : Space n × Space n => q p.1) μ :=
    integrable_sum Finset.univ fun i _ =>
      integrable_sum Finset.univ fun j _ =>
        ((hx i j).1).const_mul (S i j)
  have hint_qy : Integrable (fun p : Space n × Space n => q p.2) μ :=
    integrable_sum Finset.univ fun i _ =>
      integrable_sum Finset.univ fun j _ =>
        ((hy i j).1).const_mul (S i j)
  have hint_sqSx : Integrable (fun p : Space n × Space n => sqNorm (S.mulVec p.1)) μ := by
    have h : (fun p : Space n × Space n => sqNorm (S.mulVec p.1)) =
        fun p => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (S i j * S i k) * (p.1 j * p.1 k) := by
      funext p
      simp only [sqNorm, sq, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h]
    exact integrable_sum Finset.univ fun i _ =>
      integrable_sum Finset.univ fun j _ =>
        integrable_sum Finset.univ fun k _ =>
          ((hx j k).1).const_mul (S i j * S i k)
  have hint_Sxx : Integrable (fun p : Space n × Space n =>
      ∑ i : Fin n, S.mulVec p.1 i * p.1 i) μ := by
    have h : (fun p : Space n × Space n => ∑ i : Fin n, S.mulVec p.1 i * p.1 i) =
        fun p => q p.1 := by
      funext p
      exact hqx p.1
    rw [h]
    exact hint_qx
  have hint_Sxy : Integrable (fun p : Space n × Space n =>
      ∑ i : Fin n, S.mulVec p.1 i * p.2 i) μ := by
    have h : (fun p : Space n × Space n => ∑ i : Fin n, S.mulVec p.1 i * p.2 i) =
        fun p => ∑ i : Fin n, ∑ j : Fin n, S i j * (p.1 j * p.2 i) := by
      funext p
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h]
    exact integrable_sum Finset.univ fun i _ =>
      integrable_sum Finset.univ fun j _ =>
        (hxy j i).const_mul (S i j)
  have hint_xy : Integrable (fun p : Space n × Space n =>
      ∑ i : Fin n, p.1 i * p.2 i) μ :=
    integrable_sum Finset.univ fun i _ => hxy i i
  have hint_cost_Sxy : Integrable (fun p : Space n × Space n =>
      sqNorm (S.mulVec p.1 - p.2)) μ := by
    have h : (fun p : Space n × Space n => sqNorm (S.mulVec p.1 - p.2)) =
        fun p => sqNorm (S.mulVec p.1) - 2 * (∑ i : Fin n, S.mulVec p.1 i * p.2 i) +
          sqNorm p.2 := by
      funext p
      exact hsq_sub (S.mulVec p.1) p.2
    rw [h]
    exact (hint_sqSx.sub (hint_Sxy.const_mul 2)).add hint_sqy
  have hint_cost_Sxx : Integrable (fun p : Space n × Space n =>
      sqNorm (S.mulVec p.1 - p.1)) μ := by
    have h : (fun p : Space n × Space n => sqNorm (S.mulVec p.1 - p.1)) =
        fun p => sqNorm (S.mulVec p.1) - 2 * (∑ i : Fin n, S.mulVec p.1 i * p.1 i) +
          sqNorm p.1 := by
      funext p
      exact hsq_sub (S.mulVec p.1) p.1
    rw [h]
    exact (hint_sqSx.sub (hint_Sxx.const_mul 2)).add hint_sqx
  have hint_cost_xy : Integrable (fun p : Space n × Space n =>
      sqNorm (p.1 - p.2)) μ := by
    have h : (fun p : Space n × Space n => sqNorm (p.1 - p.2)) =
        fun p => sqNorm p.1 - 2 * (∑ i : Fin n, p.1 i * p.2 i) + sqNorm p.2 := by
      funext p
      exact hsq_sub p.1 p.2
    rw [h]
    exact (hint_sqx.sub (hint_xy.const_mul 2)).add hint_sqy
  have heq_sq : (∫ p, sqNorm p.2 ∂μ) = ∫ p, sqNorm p.1 ∂μ := by
    have h1 : (fun p : Space n × Space n => sqNorm p.1) =
        fun p => ∑ i : Fin n, p.1 i * p.1 i := by
      funext p
      simp only [sqNorm, sq]
    have h2 : (fun p : Space n × Space n => sqNorm p.2) =
        fun p => ∑ i : Fin n, p.2 i * p.2 i := by
      funext p
      simp only [sqNorm, sq]
    rw [h1, h2, integral_sum Finset.univ (fun i _ => (hy i i).1),
      integral_sum Finset.univ (fun i _ => (hx i i).1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hy i i).2, (hx i i).2]
  have heq_q : (∫ p, q p.1 ∂μ) = ∫ p, q p.2 ∂μ := by
    dsimp only [q]
    rw [integral_sum Finset.univ (fun i _ =>
          integrable_sum Finset.univ fun j _ => ((hx i j).1).const_mul (S i j)),
        integral_sum Finset.univ (fun i _ =>
          integrable_sum Finset.univ fun j _ => ((hy i j).1).const_mul (S i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sum Finset.univ (fun j _ => ((hx i j).1).const_mul (S i j)),
        integral_sum Finset.univ (fun j _ => ((hy i j).1).const_mul (S i j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_const_mul, (hx i j).2, (hy i j).2]
  have hstep1 : (∫ p, sqNorm (S.mulVec p.1 - p.1) ∂μ) ≤
      ∫ p, sqNorm (S.mulVec p.1 - p.2) ∂μ := by
    have hint_dsq : Integrable (fun p : Space n × Space n => sqNorm p.2 - sqNorm p.1) μ :=
      hint_sqy.sub hint_sqx
    have hint_dq : Integrable (fun p : Space n × Space n => q p.1 - q p.2) μ :=
      hint_qx.sub hint_qy
    have hint_mid : Integrable (fun p : Space n × Space n =>
        sqNorm (S.mulVec p.1 - p.1) + (sqNorm p.2 - sqNorm p.1)) μ :=
      hint_cost_Sxx.add hint_dsq
    have hint_lhs : Integrable (fun p : Space n × Space n =>
        sqNorm (S.mulVec p.1 - p.1) + (sqNorm p.2 - sqNorm p.1) + (q p.1 - q p.2)) μ :=
      hint_mid.add hint_dq
    have hpt1 : (fun p : Space n × Space n =>
        sqNorm (S.mulVec p.1 - p.1) + (sqNorm p.2 - sqNorm p.1) + (q p.1 - q p.2)) ≤
        fun p => sqNorm (S.mulVec p.1 - p.2) := by
      intro p
      have h1 := hid p.1 p.2
      have h2 := hq_nonneg (p.1 - p.2)
      linarith
    have hle1 := integral_mono hint_lhs hint_cost_Sxy hpt1
    have hlhs_eq :
        (∫ p, sqNorm (S.mulVec p.1 - p.1) + (sqNorm p.2 - sqNorm p.1) + (q p.1 - q p.2) ∂μ) =
        ∫ p, sqNorm (S.mulVec p.1 - p.1) ∂μ := by
      rw [integral_add hint_mid hint_dq,
          integral_add hint_cost_Sxx hint_dsq,
          integral_sub hint_sqy hint_sqx,
          integral_sub hint_qx hint_qy,
          heq_sq, heq_q]
      ring
    linarith
  have hstep2 : (∫ p, sqNorm (p.1 - p.2) ∂μ) ≤
      2 * (∫ p, sqNorm (S.mulVec p.1 - p.1) ∂μ) +
        2 * (∫ p, sqNorm (S.mulVec p.1 - p.2) ∂μ) := by
    have hint_2a : Integrable (fun p : Space n × Space n =>
        2 * sqNorm (S.mulVec p.1 - p.1)) μ :=
      hint_cost_Sxx.const_mul 2
    have hint_2b : Integrable (fun p : Space n × Space n =>
        2 * sqNorm (S.mulVec p.1 - p.2)) μ :=
      hint_cost_Sxy.const_mul 2
    have hint_rhs : Integrable (fun p : Space n × Space n =>
        2 * sqNorm (S.mulVec p.1 - p.1) + 2 * sqNorm (S.mulVec p.1 - p.2)) μ :=
      hint_2a.add hint_2b
    have hle2 := integral_mono hint_cost_xy hint_rhs (fun p => htri p.1 p.2)
    rw [integral_add hint_2a hint_2b, integral_const_mul, integral_const_mul] at hle2
    exact hle2
  linarith [hstep1, hstep2]

end CubeLocal
