-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Defs.Geometry
public import CubeLocal.Proofs.BallMoment
public import CubeLocal.Proofs.CubeMoments
public import CubeLocal.Proofs.RadialGap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n}

abbrev Double (n : ℕ) := Space (n+n)
def left (v : Double n) : Space n := fun i => v (Fin.castAdd n i)
def right (v : Double n) : Space n := fun i => v (Fin.natAdd n i)
def pair (x z : Space n) : Double n := fun i => Sum.elim x z (finSumFinEquiv.symm i)

@[simp] theorem pair_left (x z : Space n) (i : Fin n) : pair x z (Fin.castAdd n i) = x i := by
  unfold pair; rw [finSumFinEquiv_symm_apply_castAdd]; rfl
@[simp] theorem pair_right (x z : Space n) (i : Fin n) : pair x z (Fin.natAdd n i) = z i := by
  unfold pair; rw [finSumFinEquiv_symm_apply_natAdd]; rfl
@[simp] theorem pair_right' (x z : Space n) (i : Fin n) : pair x z (i.addNat n) = z i := by
  simpa only [Fin.natAdd_eq_addNat] using pair_right x z i

@[simp] theorem left_pair (x z : Space n) : left (pair x z) = x := by
  exact funext (pair_left x z)
@[simp] theorem right_pair (x z : Space n) : right (pair x z) = z := by
  exact funext (pair_right x z)
@[simp] theorem pair_left_right (v : Double n) : pair (left v) (right v) = v := by
  ext i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, pair_left, pair_right] <;> rfl
theorem ext_pair {x y : Double n} (hl : left x = left y) (hr : right x = right y) :
    x = y := by rw [← pair_left_right x, hl, hr, pair_left_right]

@[simp] theorem left_zero : left (0 : Double n) = 0 := rfl
@[simp] theorem right_zero : right (0 : Double n) = 0 := rfl
@[simp] theorem pair_zero : pair (0 : Space n) 0 = 0 := pair_left_right 0
@[simp] theorem left_add (v u : Double n) : left (v+u) = left v + left u := rfl
@[simp] theorem right_add (v u : Double n) : right (v+u) = right v + right u := rfl
@[simp] theorem left_smul (a : ℝ) (v : Double n) : left (a • v) = a • left v := rfl
@[simp] theorem right_smul (a : ℝ) (v : Double n) : right (a • v) = a • right v := rfl
@[simp] theorem left_neg (v : Double n) : left (-v) = -left v := rfl
@[simp] theorem right_neg (v : Double n) : right (-v) = -right v := rfl
theorem pair_add (x y z u : Space n) : pair (x+y) (z+u) = pair x z + pair y u :=
  ext_pair (by simp) (by simp)
theorem pair_smul (a : ℝ) (x z : Space n) : pair (a • x) (a • z) = a • pair x z :=
  ext_pair (by simp) (by simp)

def join (n : ℕ) : (Space n × Space n) ≃ᵐ Double n :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

@[simp] theorem join_apply (u : Space n × Space n) : join n u = pair u.1 u.2 := by
  ext i
  simp [join, pair, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  cases finSumFinEquiv.symm i <;> rfl

theorem preserve (n : ℕ) : MeasurePreserving (join n) :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => ℝ))

theorem integral_pair (g : Density (n+n)) :
    (∫ v, g v) = ∫ u : Space n × Space n, g (pair u.1 u.2) := by
  simpa using ((preserve n).integral_comp' g).symm

@[fun_prop] theorem continuous_left : Continuous (left (n := n)) :=
  continuous_pi fun _ => continuous_apply _
@[fun_prop] theorem continuous_right : Continuous (right (n := n)) :=
  continuous_pi fun _ => continuous_apply _
@[fun_prop] theorem continuous_pair : Continuous (fun u : Space n × Space n => pair u.1 u.2) := by
  apply continuous_pi
  intro i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, pair_left, pair_right] <;> fun_prop

theorem mem_cube_iff (x : Space n) : x ∈ cube n ↔ ∀ i, |x i| ≤ 1 :=
  ⟨fun hx i => abs_le.mpr ⟨hx.1 i, hx.2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

theorem cube_norm (x : Space n) : x ∈ cube n ↔ ‖x‖ ≤ 1 := by
  rw [mem_cube_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  simp [Real.norm_eq_abs]

theorem pair_cube (x z : Space n) : pair x z ∈ cube (n+n) ↔ x ∈ cube n ∧ z ∈ cube n := by
  simp only [mem_cube_iff]
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd n i),
      fun i => by simpa using h (Fin.natAdd n i)⟩
  · rintro ⟨hx,hz⟩ i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl i => simpa using hx i
    | inr i => simpa using hz i

theorem split_cube (v : Double n) : v ∈ cube (n+n) ↔ left v ∈ cube n ∧ right v ∈ cube n := by
  simpa only [pair_left_right] using pair_cube (left v) (right v)

theorem zero_cube (n : ℕ) : (0 : Space n) ∈ cube n := (cube_norm _).mpr (by simp)

/-- The normalized version of the level-set sandwich in §6. -/
def Levels (f : Density n) : Prop :=
  dilate (1 + eta n)⁻¹ (cube n) ⊆ level f (smallLevel n) ∧
  level f (smallLevel n) ⊆ level f 1 ∧ level f 1 ⊆ cube n

def Y (f : Density n) : Density (n+n) := fun v => f (left v) * unif (cube n) (right v)

@[simp] theorem Y_pair (f : Density n) (x z : Space n) :
    Y f (pair x z) = f x * unif (cube n) z := by simp [Y]

theorem Y_law (hf : EvenLaw f) : EvenLaw (Y f) := by
  have hQ := (cube_body n).evenLaw
  refine ⟨fun v => mul_nonneg (hf.nonneg _) (hQ.nonneg _), ?_, ?_, ?_, ?_⟩
  · intro v; simp [Y,hf.even,hQ.even]
  · intro v b hb
    have hv := (cube_body n).vol_pos
    have hb' := lt_of_le_of_lt (mul_nonneg (hf.nonneg (left v)) (hQ.nonneg (right v))) hb
    by_cases hz : right v ∈ cube n
    · have hlt : f (left v) < b * vol (cube n) := by
        simp only [Y,unif,indicator_of_mem hz, ← div_eq_mul_inv] at hb
        exact (div_lt_iff₀ hv).mp hb
      filter_upwards [continuous_left.continuousAt (hf.usc _ _ hlt)] with u hu
      by_cases hzu : right u ∈ cube n
      · simp only [Y, unif, indicator_of_mem hzu, ← div_eq_mul_inv]
        exact (div_lt_iff₀ hv).mpr hu
      · simpa [Y, unif, hzu] using hb'
    · filter_upwards [continuous_right.continuousAt
        ((cube_body n).compact.isClosed.isOpen_compl.mem_nhds hz)] with u hu
      simpa [Y, unif, show right u ∉ cube n from hu] using hb'
  · intro v u t ht ht'
    simp only [Y, left_add, right_add, left_smul, right_smul,
      Real.mul_rpow (hf.nonneg _) (hQ.nonneg _)]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hf.concave _ _ t ht ht') (hQ.concave _ _ t ht ht')
      (mul_nonneg (Real.rpow_nonneg (hQ.nonneg _) _) (Real.rpow_nonneg (hQ.nonneg _) _))
      (hf.nonneg _)
  · rw [integral_pair]
    simp_rw [Y_pair]
    rw [Measure.volume_eq_prod, integral_prod_mul, hf.mass, hQ.mass, mul_one]

end Product
end CubeLocal
