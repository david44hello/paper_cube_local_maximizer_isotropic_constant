-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeLocal.Proofs.Heat.Energy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace CubeLocal
namespace Heat

variable {n : ℕ} {t δ B : ℝ} {g : Density n}

/-- A summable Fourier series paired with an L¹ function. The summability assumption
gives an absolute uniform bound and justifies both the pairing and the interchange. -/
theorem integrate_series (hg : Integrable g (U n)) (a : Index n → ℝ)
    (hs : Summable (fun k => |a k| * amplitude k)) :
    Integrable (fun x => g x * ∑' k, wave k x * a k) (U n) ∧
    HasSum (fun k => coeff g k * a k) (∫ x, g x * ∑' k, wave k x * a k ∂U n) := by
  have hnorm (x : Space n) (k : Index n) : ‖wave k x * a k‖ ≤ |a k| * amplitude k := by
    rw [norm_mul, Real.norm_eq_abs (a k), mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_wave k x) (abs_nonneg _)
  have hsum (x : Space n) : Summable fun k => wave k x * a k :=
    hs.of_norm_bounded (hnorm x)
  have hb (x : Space n) : ‖∑' k, wave k x * a k‖ ≤ ∑' k, |a k| * amplitude k :=
    (norm_tsum_le_tsum_norm (hsum x).norm).trans
      ((hsum x).norm.tsum_le_tsum (hnorm x) hs)
  have hm : Measurable (fun x => ∑' k, wave k x * a k) :=
    Measurable.tsum (fun k => (continuous_wave k).measurable.mul measurable_const)
  refine ⟨hg.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hb), ?_⟩
  have hint (k : Index n) :
      Integrable (fun x => g x * (wave k x * a k)) (U n) := by
    simp_rw [← mul_assoc]
    exact (mul_wave_integrable hg k).mul_const _
  have ht : HasSum (fun k => ∫ x, g x * (wave k x * a k) ∂U n)
      (∫ x, g x * ∑' k, wave k x * a k ∂U n) := by
    apply hasSum_integral_of_dominated_convergence
      (fun k x => |g x| * (|a k| * amplitude k)) (fun k => (hint k).aestronglyMeasurable)
    · intro k
      filter_upwards with x
      rw [norm_mul, Real.norm_eq_abs (g x)]
      exact mul_le_mul_of_nonneg_left (hnorm x k) (abs_nonneg _)
    · exact ae_of_all _ fun x => hs.mul_left _
    · simp_rw [tsum_mul_left]
      exact hg.abs.mul_const _
    · exact ae_of_all _ fun x => (hsum x).hasSum.mul_left _
  simpa only [← mul_assoc, integral_mul_const, coeff] using ht

private theorem rectangles (n : ℕ) :
    Tendsto (fun s : Finset ℕ => Fintype.piFinset fun _ : Fin n => s) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [eventually_ge_atTop (s.biUnion fun k => Finset.univ.image k)] with r hr
  intro k hk
  exact Fintype.mem_piFinset.mpr fun i => hr (Finset.mem_biUnion.mpr
    ⟨k, hk, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)

theorem kernel_summable (ht : 0 < t) (x : Space n) :
    Summable (fun k : Index n => |wave k x * damp t k| * amplitude k) := by
  refine .of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (amplitude_nonneg _))
    (fun k => ?_) (summable_boxMajor n ht)
  rw [abs_mul, abs_of_nonneg (damp_nonneg _ _), boxMajor_eq, sq, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by simpa using norm_wave k x) (amplitude_nonneg k)) (damp_nonneg t k)

/-- The cube product kernel agrees pointwise with its absolutely convergent
multidimensional cosine expansion. Take the limit over finite rectangles. -/
theorem kernel_expansion (ht : 0 < t) (x y : Space n) :
    kernel t x y = ∑' k, wave k y * (wave k x * damp t k) := by
  let F (k : Index n) := ∏ i, intervalTerm t (x i) (y i) (k i)
  have he (k : Index n) : F k = wave k y * (wave k x * damp t k) := by
    unfold F intervalTerm wave
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, damp_prod]
    ring
  have hs : Summable F := by
    apply (summable_boxMajor n ht).of_norm_bounded
    intro k
    unfold F
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun _ _ => by simpa only [Real.norm_eq_abs] using norm_term t _ _ _)
  have h₁ : Tendsto (fun s : Finset ℕ => ∑ k ∈ Fintype.piFinset (fun _ : Fin n => s), F k)
      atTop (𝓝 (∑' k, F k)) := hs.hasSum.comp (rectangles n)
  have h₂ : Tendsto (fun s : Finset ℕ => ∑ k ∈ Fintype.piFinset (fun _ : Fin n => s), F k)
      atTop (𝓝 (kernel t x y)) := by
    unfold F kernel
    simp_rw [Finset.sum_prod_piFinset (g := fun i => intervalTerm t (x i) (y i))]
    exact tendsto_finsetProd _ fun i _ => (summable_intervalTerm ht (x i) (y i)).hasSum
  rw [tendsto_nhds_unique h₂ h₁]
  exact tsum_congr he

/-- The Neumann heat operator defined by its product kernel for positive times. -/
def P (t : ℝ) (g : Density n) (x : Space n) : ℝ :=
  ∫ y, g y * kernel t x y ∂U n

theorem integrable_kernel (hg : Integrable g (U n)) (ht : 0 < t) (x : Space n) :
    Integrable (fun y => g y * kernel t x y) (U n) := by
  simp_rw [kernel_expansion ht]
  exact (integrate_series hg _ (kernel_summable ht x)).1

theorem P_expansion (hg : Integrable g (U n)) (ht : 0 < t) (x : Space n) :
    P t g x = ∑' k, wave k x * (coeff g k * damp t k) := by
  unfold P
  simp_rw [kernel_expansion ht]
  rw [← (integrate_series hg _ (kernel_summable ht x)).2.tsum_eq]
  exact tsum_congr fun k => by ring

theorem P_summable (hg : Integrable g (U n)) (ht : 0 < t) :
    Summable (fun k => |coeff g k * damp t k| * amplitude k) := by
  refine .of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (amplitude_nonneg _))
    (fun k => ?_) ((summable_boxMajor n ht).mul_left (∫ x, |g x| ∂U n))
  rw [abs_mul, abs_of_nonneg (damp_nonneg _ _), boxMajor_eq]
  calc
    _ ≤ ((∫ x, |g x| ∂U n) * amplitude k * damp t k) * amplitude k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (coeff_bound hg k) (damp_nonneg _ _)) (amplitude_nonneg _)
    _ = _ := by ring

theorem pairing_integrable (hg : Integrable g (U n)) (ht : 0 < t) :
    Integrable (fun x => g x * P t g x) (U n) := by
  simp_rw [P_expansion hg ht]
  exact (integrate_series hg _ (P_summable hg ht)).1

theorem pairing_eq (hg : Integrable g (U n)) (ht : 0 < t) :
    (∫ x, g x * P t g x ∂U n) = energy g t := by
  simp_rw [P_expansion hg ht]
  rw [← (integrate_series hg _ (P_summable hg ht)).2.tsum_eq]
  exact tsum_congr fun k => by ring

theorem Data.pairing_bound (h : Data g δ B) (hn : 2 ≤ n) :
    IntegrableOn (fun t => ∫ x, g x * P t g x ∂U n) (Ioi 0) ∧
    (∫ t in Ioi 0, ∫ x, g x * P t g x ∂U n) ≤ 36 * prefactor B * phi n δ := by
  have he : (fun t => ∫ x, g x * P t g x ∂U n) =ᵐ[volume.restrict (Ioi 0)] energy g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact pairing_eq h.integrable ht
  rw [integral_congr_ae he]
  exact ⟨h.time_integrable.congr_fun_ae he.symm, h.time_bound hn⟩

end Heat
end CubeLocal
