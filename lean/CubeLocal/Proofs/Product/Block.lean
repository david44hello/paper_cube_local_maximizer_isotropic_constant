-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Fit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n}

theorem weight_eq_of_norm (f : Density n) {x y : Double n}
    (hl : left x = left y) (hr : ‖right x‖ = ‖right y‖) : w (Y f) x = w (Y f) y := by
  have hm : right x ∈ cube n ↔ right y ∈ cube n := by rw [cube_norm,cube_norm,hr]
  by_cases h : right x ∈ cube n
  · simp [w,Y,hl,unif,h,hm.mp h]
  · simp [w,Y,hl,unif,h,mt hm.mpr h]

theorem mem_L_of_norm (f : Density n) {x y : Double n}
    (hl : left x = left y) (hr : ‖right x‖ = ‖right y‖) :
    x ∈ L (Y f) ↔ y ∈ L (Y f) := by
  have he (t : ℝ) : w (Y f) (t • x) = w (Y f) (t • y) :=
    weight_eq_of_norm f (by rw [left_smul,left_smul,hl]) (by simp [norm_smul,hr])
  simp only [L, Convex.mem_ballBody_iff, Convex.ballBodyIntegral_def, he]

def lift (S : Frame n) : Frame (n+n) where
  toFun v := pair (left v) (S (right v))
  invFun v := pair (left v) (S.symm (right v))
  left_inv v := by simp
  right_inv v := by simp
  map_add' x y := by simp [pair_add]
  map_smul' a x := by simp [pair_smul]

theorem lift_signed {S : Frame n} (hs : signedPermutation S) : signedPermutation (lift S) := by
  obtain ⟨σ,ε,hε,he⟩ := hs
  let τ : Equiv.Perm (Fin (n+n)) := (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl _) σ)).trans finSumFinEquiv
  refine ⟨τ, pair (fun _ => 1) ε, ?_, ?_⟩
  · intro i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp [hε]
  · intro v i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    have ht (j : Fin n ⊕ Fin n) : τ (finSumFinEquiv j) =
        finSumFinEquiv (Equiv.sumCongr (Equiv.refl _) σ j) := by
      simp only [τ,Equiv.trans_apply,Equiv.symm_apply_apply]
    rw [ht]
    cases i <;> simp only [lift, LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, pair_left, pair_right,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, one_mul, he] <;> rfl

theorem norm_signed {S : Frame n} (hs : signedPermutation S) (x : Space n) : ‖S x‖ = ‖x‖ := by
  obtain ⟨σ,ε,hε,he⟩ := hs
  have h (i : Fin n) : ‖S x i‖ = ‖x (σ i)‖ := by simp [he,hε]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).trans_le (norm_le_pi_norm _ _)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact (h j).symm.trans_le (norm_le_pi_norm _ _)

theorem lift_preserves (f : Density n) {S : Frame n} (hs : signedPermutation S) :
    lift S '' reduced f = reduced f := by
  have he (v : Double n) : lift S v ∈ L (Y f) ↔ v ∈ L (Y f) := by
    apply mem_L_of_norm f
    · change left (pair (left v) _) = _
      simp
    · change ‖right (pair (left v) (S (right v)))‖ = _
      simp [norm_signed hs]
  ext x
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    rw [map_smul]
    exact ⟨_,(he v).mpr hv,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,rfl⟩ := (lift S).surjective v
    exact ⟨_,⟨u,(he u).mp hv,rfl⟩,map_smul _ _ _⟩

def signs (ε : Space n) (h : ∀ i, |ε i| = 1) : Frame n where
  toFun x i := ε i * x i
  invFun x i := ε i * x i
  left_inv x := by
    ext i
    have hs : (ε i)^2 = 1 := by rw [← sq_abs,h]; norm_num
    simp [← mul_assoc,← sq,hs]
  right_inv x := by
    ext i
    have hs : (ε i)^2 = 1 := by rw [← sq_abs,h]; norm_num
    simp [← mul_assoc,← sq,hs]
  map_add' x y := by ext; simp [mul_add]
  map_smul' a x := by ext; simp; ring

def perm (σ : Equiv.Perm (Fin n)) : Frame n where
  toFun x i := x (σ i)
  invFun x i := x (σ.symm i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {A : Frame (n+n)}

theorem commute_pair (h : equivariant (reduced f) A) {S : Frame n}
    (hs : signedPermutation S) (x z : Space n) :
    A (pair x (S z)) = pair (left (A (pair x z))) (S (right (A (pair x z)))) := by
  have he := h (lift S) (lift_signed hs) (lift_preserves f hs) (pair x z)
  change _ = A (pair (left (pair x z)) (S (right (pair x z)))) at he
  rw [left_pair,right_pair] at he
  exact he.symm

theorem horizontal (h : equivariant (reduced f) A) (x : Space n) :
    A (pair x 0) = pair (left (A (pair x 0))) 0 := by
  let S := signs (fun _ : Fin n => -1) (by simp)
  have hs : signedPermutation S := ⟨Equiv.refl _,fun _ => -1,by simp,fun _ _ => rfl⟩
  have he := commute_pair h hs x 0
  rw [map_zero] at he
  apply ext_pair (by simp)
  rw [right_pair]
  ext i
  have hi := congrArg (fun v => right v i) he
  simp only [right_pair] at hi
  change _ = -1 * right (A (pair x 0)) i at hi
  rw [Pi.zero_apply]; linarith

def diag (A : Frame (n+n)) (i : Fin n) := right (A (pair 0 (Pi.single i 1))) i

theorem diag_eq (h : equivariant (reduced f) A) (i j : Fin n) : diag A i = diag A j := by
  let σ := Equiv.swap i j
  have hs : signedPermutation (perm σ) :=
    ⟨σ, fun _ => 1, by simp, fun x l => (one_mul (x (σ l))).symm⟩
  have he : perm σ (Pi.single i 1) = Pi.single j 1 := by
    ext l
    change (Pi.single i 1 : Space n) (σ l) = _
    by_cases hl : l = j
    · simp [hl,σ]
    · have hn : σ l ≠ i := fun h' => hl (σ.injective (h'.trans (by simp [σ])))
      simp [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hl]
  have hh := commute_pair h hs 0 (Pi.single i 1)
  rw [he] at hh
  unfold diag
  rw [hh,right_pair]
  change _ = right _ (σ j)
  simp [σ]

theorem vertical (h : equivariant (reduced f) A) (j : Fin n) (z : Space n) :
    A (pair 0 z) = pair 0 (diag A j • z) := by
  have hc (ε : Space n) (he : ∀ i, |ε i| = 1) :
      A (pair 0 (fun i => ε i * z i)) =
      pair (left (A (pair 0 z))) (fun i => ε i * right (A (pair 0 z)) i) :=
    commute_pair (S := signs ε he) h ⟨Equiv.refl _,ε,he,fun _ _ => rfl⟩ 0 z
  apply ext_pair
  · have he := hc (fun _ => -1) (by simp)
    have hz : pair (0:Space n) (fun i => -1 * z i) = -pair 0 z :=
      ext_pair (by simp) (by ext; simp)
    rw [hz,map_neg] at he
    have hl := congrArg left he
    rw [left_neg,left_pair] at hl
    rw [left_pair]
    ext i
    have := congrFun hl i
    simp only [Pi.neg_apply] at this
    rw [Pi.zero_apply]
    linarith
  · rw [right_pair]
    ext i
    let ε : Space n := fun l => if l = i then 1 else -1
    have he := hc ε (by intro l; simp [ε]; split <;> norm_num)
    have hz : pair (0:Space n) z + pair 0 (fun l => ε l * z l) =
        (2*z i) • pair 0 (Pi.single i 1) := by
      apply ext_pair (by simp)
      ext l
      by_cases hl : l = i <;> simp [hl,ε]
      ring
    have ha := congrArg (fun v => right (A v) i) hz
    simp only [map_add,map_smul,he,right_pair,right_add,right_smul, Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,show ε i = 1 by simp [ε]] at ha
    rw [Pi.smul_apply, smul_eq_mul, ← diag_eq h i j]
    unfold diag
    linarith only [ha]

theorem block_decomposition (hn : 0 < n) (h : equivariant (reduced f) A) :
    ∃ U : Frame n, ∃ d : ℝ, ∀ x z, A (pair x z) = pair (U x) (d • z) := by
  let T : Space n →ₗ[ℝ] Space n :=
    { toFun := fun x => left (A (pair x 0))
      map_add' := fun x y => by
        rw [show pair (x+y) 0 = pair x 0 + pair y 0 by simp [← pair_add],map_add,left_add]
      map_smul' := fun c x => by
        rw [show pair (c • x) 0 = c • pair x 0 by simp [← pair_smul],map_smul,left_smul]
        rfl }
  have hi : Function.Injective T := by
    intro x y he
    have he' : A (pair x 0) = A (pair y 0) :=
      (horizontal h x).trans ((congrArg (fun u => pair u 0) he).trans (horizontal h y).symm)
    simpa using congrArg left (A.injective he')
  let U := LinearEquiv.ofBijective T ⟨hi, LinearMap.surjective_of_injective hi⟩
  let j : Fin n := ⟨0,hn⟩
  refine ⟨U,diag A j,fun x z => ?_⟩
  rw [show pair x z = pair x 0 + pair 0 z by simp [← pair_add],
    map_add,horizontal h,vertical h j,← pair_add,add_zero,zero_add]
  rfl

end Product
end CubeLocal
