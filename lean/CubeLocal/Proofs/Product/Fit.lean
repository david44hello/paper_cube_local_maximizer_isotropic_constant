-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Product.Tensor
public import CubeLocal.Proofs.BallMoment.TwoLevel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace Product

open BallMoment
variable {n : ℕ} {f : Density n}

def outer (n : ℕ) := 1 + 2 * eta n
def lo (n : ℕ) := 1 - 20 * radius n
def hi (n : ℕ) := 1 + 20 * radius n

theorem numeric (hn : 2 ≤ n) :
    0 < radius n ∧ radius n ≤ 1 / 1000000 ∧
    n * radius n = 1 / 1000000 ∧ smallLevel n = radius n/10 ∧
    radius (n+n) = radius n/2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  unfold radius smallLevel
  rw [Nat.cast_add]
  refine ⟨by positivity, (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith)), ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem outer_pos (n : ℕ) : 0 < outer n := by unfold outer eta radius; positivity
theorem lo_pos (hn : 2 ≤ n) : 0 < lo n := by unfold lo; linarith [(numeric hn).2.1]
theorem p_eq (n : ℕ) : p n = 2*(n:ℝ)+2 := by unfold p; push_cast; ring
theorem p_pos (n : ℕ) : 0 < p n := by rw [p_eq]; positivity

theorem small_powers (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ 2*n+2) :
    99/100 ≤ lo n ^ k ∧ hi n ^ k ≤ 101/100 := by
  obtain ⟨hp,hb,he,_⟩ := numeric hn
  have hk' : (k:ℝ) ≤ 2*(n:ℝ)+2 := by exact_mod_cast hk
  have hl : 999/1000 ≤ lo n ^ k := by
    have h := one_add_mul_le_pow (show -2 ≤ -(20*radius n) by linarith) k
    unfold lo
    rw [sub_eq_add_neg]
    linarith [mul_le_mul_of_nonneg_right hk' hp.le]
  refine ⟨by linarith, ?_⟩
  have hm : hi n * lo n ≤ 1 := by unfold lo hi; nlinarith [sq_nonneg (radius n)]
  have hu : 0 ≤ hi n := by unfold hi; positivity
  have he' : hi n ^ k * lo n ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hu (lo_pos hn).le) hm
  nlinarith [mul_le_mul_of_nonneg_left hl (pow_nonneg hu k)]

theorem dilate_cube_iff {r : ℝ} (hr : 0 < r) (x : Space n) :
    x ∈ dilate r (cube n) ↔ ‖x‖ ≤ r := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ((cube_norm _).mp hy)
  · intro hx
    refine ⟨r⁻¹ • x, (cube_norm _).mpr ?_, smul_inv_smul₀ hr.ne' _⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr, mul_one]
    exact hx

theorem cube_mono {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    dilate r (cube n) ⊆ dilate s (cube n) := fun x hx =>
  (dilate_cube_iff (hr.trans_le hrs) x).mpr (((dilate_cube_iff hr x).mp hx).trans hrs)

theorem two_data (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) :
    TwoLevelData (Y f) (smallLevel n) (eta n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine ⟨by omega, Y_law hf, by unfold smallLevel; positivity, ?_,
    by unfold eta radius; positivity, ?_, ?_⟩
  · unfold smallLevel
    push_cast
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  · unfold eta radius
    push_cast
    field_simp
    linarith
  · intro v hv
    obtain ⟨hl,hr⟩ := (level_Y hf 1 v).mp hv
    have hp : 0 < 1 + eta n := by unfold eta radius; positivity
    refine ⟨(1+eta n)⁻¹ • v, (level_Y hf _ _).mpr ?_, smul_inv_smul₀ hp.ne' _⟩
    refine ⟨hs.1 ⟨left v,hs.2.2 hl,rfl⟩, (cube_norm _).mpr ?_⟩
    rw [right_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
    exact ((cube_norm _).mp hr).trans (by unfold eta radius; exact le_add_of_nonneg_right (by positivity))

theorem product_cubes (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) :
    dilate (outer n / (1 + radius (n+n))) (cube (n+n)) ⊆ L (Y f) ∧
    L (Y f) ⊆ dilate (outer n) (cube (n+n)) := by
  have d := two_data hn hf hs
  obtain ⟨_,hl,hu,_⟩ := lemma_5_1 d.dim d.law d.s_pos d.s_le d.h_pos d.h_le d.fit
  obtain ⟨hp,hb,_,he,ht⟩ := numeric hn
  have ho := outer_pos n
  have ht' : 0 < 1 + radius (n+n) := by rw [ht]; positivity
  have hd : 0 < 1 + eta n := by unfold eta; positivity
  constructor
  · have hs' : smallLevel n / p n ≤ radius n/10 := by
      rw [he, div_le_iff₀ (p_pos n),p_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : outer n / (1+radius (n+n)) ≤ Real.exp (-smallLevel n / p n) / (1+eta n) := by
      rw [div_le_div_iff₀ ht' hd, neg_div,ht]
      have h1 := Real.add_one_le_exp (-(smallLevel n / p n))
      have h2 := mul_le_mul_of_nonneg_right
        (show 1 - radius n/10 ≤ Real.exp (-(smallLevel n / p n)) by linarith) (show 0 ≤ 1 + radius n/2 by positivity)
      unfold outer eta
      nlinarith [mul_le_mul_of_nonneg_right hb hp.le]
    apply (cube_mono (div_pos ho ht') hle).trans
    rintro _ ⟨v,hv,rfl⟩
    dsimp only
    rw [div_eq_mul_inv,mul_smul]
    apply hl
    refine ⟨(1+eta n)⁻¹ • v,(level_Y hf _ _).mpr ?_,rfl⟩
    obtain ⟨hx,hz⟩ := (split_cube v).mp hv
    refine ⟨hs.1 ⟨left v,hx,rfl⟩,(cube_norm _).mpr ?_⟩
    rw [right_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_le_iff₀ hd,mul_one]
    exact ((cube_norm _).mp hz).trans (by unfold eta; linarith)
  · intro v hv
    obtain ⟨u,hu',rfl⟩ := hu hv
    obtain ⟨hx,hz⟩ := (level_Y hf 1 u).mp hu'
    exact ⟨u,(split_cube u).mpr ⟨hs.2.2 hx,hz⟩,rfl⟩

theorem lo_le_inner (hn : 2 ≤ n) : lo n ≤ outer n / (1 + radius (n+n)) := by
  obtain ⟨hp,_,_,_,ht⟩ := numeric hn
  rw [ht,le_div_iff₀ (by positivity)]
  unfold lo outer eta
  nlinarith [sq_nonneg (radius n)]

theorem outer_le_hi (hn : 2 ≤ n) : outer n ≤ hi n := by
  unfold outer eta hi
  linarith [(numeric hn).1]

def scale {n : ℕ} (r : ℝ) (hr : 0 < r) : Frame n where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv := inv_smul_smul₀ hr.ne'
  right_inv := smul_inv_smul₀ hr.ne'
  map_add' := smul_add _
  map_smul' c x := smul_comm _ c x

def reduced (f : Density n) := dilate (outer n)⁻¹ (L (Y f))

theorem reduced_body (hn : 2 ≤ n) (hf : EvenLaw f) : Body (reduced f) :=
  (body (by omega : 0 < n+n) (Y_law hf)).frame (scale _ (inv_pos.mpr (outer_pos n)))

theorem reduced_sandwich (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) :
    sandwiched (reduced f) (radius (n+n)) := by
  obtain ⟨hl,hu⟩ := product_cubes hn hf hs
  have ho := outer_pos n
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨(outer n / (1+radius (n+n))) • v, hl ⟨v,hv,rfl⟩,?_⟩
    dsimp only
    rw [div_eq_mul_inv,mul_smul,inv_smul_smul₀ ho.ne']
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hu hv
    dsimp only
    rwa [inv_smul_smul₀ ho.ne']

theorem product_delta (hn : 2 ≤ n) (hf : EvenLaw f) (hs : Levels f) : 0 ≤ Δ f :=
  delta_nonneg (by omega) hf (two_data hn hf hs).volume_estimate

end Product
end CubeLocal
