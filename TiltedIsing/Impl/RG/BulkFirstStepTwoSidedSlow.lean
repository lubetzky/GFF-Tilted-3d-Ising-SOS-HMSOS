-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSlowCutoffGeometry
import Mathlib.Tactic

/-! # Two-sided slow contractions

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Every slow contraction has an external convolution
at each end. The two convolutions involve opposite Fourier arguments,
even when the cutoff profile itself is not even.
-/

@[expose] public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Reflection exchanges the two cutoff charts. Consequently the
external plateau at `-k` also covers the support of the slow multiplier
at `k`, without assuming an even profile. -/
theorem firstBulkExternal_neg_mul_slow (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (k : ℝ × ℝ) :
    firstIntegrationSlowMultiplier D k *
      firstIntegrationExternalCutoffSymbol D.weights ζ.toFun (2*D.d.1) (-k) =
      firstIntegrationSlowMultiplier D k := by
  by_cases hc : D.chi k = 0
  · simp [firstIntegrationSlowMultiplier,hc]
  have hp : ‖-k-liquidRootPlus D.weights‖ ≤ 2*D.d.1 ∨
      ‖-k-liquidRootMinus D.weights‖ ≤ 2*D.d.1 := by
    have h₁ : -k-liquidRootPlus D.weights = -(k-liquidRootMinus D.weights) := by
      ext <;> simp [liquidRootPlus,liquidRootMinus] <;> ring
    have h₂ : -k-liquidRootMinus D.weights = -(k-liquidRootPlus D.weights) := by
      ext <;> simp [liquidRootPlus,liquidRootMinus] <;> ring
    rw [h₁,h₂,norm_neg,norm_neg]
    rcases D.chi_support k hc with h | h
    · exact Or.inr ((momentumProductNorm_le _).trans h)
    · exact Or.inl ((momentumProductNorm_le _).trans h)
  have he := firstIntegrationExternalCutoffSymbol_one D.weights ζ.plateau ζ.support
    (2*D.d.1) (mul_pos (by norm_num) D.d.2) (by linarith) (-k) hp
  rw [he,mul_one]

private theorem character_reflect (k : ℝ × ℝ) (z : ℤ × ℤ) :
    firstBulkCharacter (-k) z = firstBulkCharacter k (-z) := by
  unfold firstBulkCharacter
  congr 1
  simp only [Prod.fst_neg,Prod.snd_neg]
  push_cast
  ring

/-- The reflected external convolution also reproduces the slow
covariance. This is needed for the other colour of a contraction. -/
theorem firstBulkReflectedExternal_reproduces_slow (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile) (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hmargin : 4*D.d.1+max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi)
    (x : ℤ × ℤ) :
    HasSum (fun z => firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (-z) *
      firstIntegrationSlowKernel D (x-z)) (firstIntegrationSlowKernel D x) := by
  have ha := (Equiv.neg (ℤ × ℤ)).summable_iff.mpr
    (firstBulkExternalKernel_summable D.weights ζ _ (mul_pos (by norm_num) D.d.2) hd)
  have h := firstBulkFourier_convolution
    (fun z => firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 (-z))
    (firstIntegrationSlowMultiplier D)
    (fun k => firstIntegrationExternalCutoffSymbol D.weights ζ.toFun (2*D.d.1) (-k))
    ha (firstBulkSlowMultiplier_integrable D) ?_ x
  · simpa only [firstBulkExternal_neg_mul_slow D ζ hsep,firstIntegrationSlowKernel] using h
  · filter_upwards [ae_restrict_mem (isCompact_Icc.prod isCompact_Icc).measurableSet] with k hk
    have hf := firstBulkExternalKernel_fourier D.weights ζ _ (mul_pos (by norm_num) D.d.2) hd
      (firstBulkExternalSymbol_unitChart_zero D.weights ζ _ (mul_pos (by norm_num) D.d.2)
        (by linarith)) (-k) (by simpa using And.intro (abs_le.mpr hk.1) (abs_le.mpr hk.2))
    have he := (Equiv.neg (ℤ × ℤ)).hasSum_iff.mpr hf
    simpa only [Function.comp_def,Equiv.neg_apply,neg_neg,character_reflect] using he

/-- Integrable multipliers have bounded lattice inverse transforms.
This supplies a uniform envelope for both external convolution sums. -/
theorem firstBulkFourierInverse_bounded (m : ℝ × ℝ → ℂ)
    (hm : IntegrableOn m momentumSquare (volume.prod volume)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖normalizedFourierInverse m x‖ ≤ C := by
  let B := momentumSquare.indicator (fun k => ‖m k‖)
  refine ⟨|((2*Real.pi )^2 : ℝ)⁻¹| *(∫ k, B k ∂(volume.prod volume)),?_,?_⟩
  · exact mul_nonneg (abs_nonneg _) (integral_nonneg (by
      intro k; by_cases hk : k ∈ momentumSquare <;> simp [B,hk]))
  · intro x
    have he : normalizedFourierInverse m x =
        (((2*Real.pi)^2 : ℝ)⁻¹) • (∫ k,
          momentumSquare.indicator (fun k => m k*firstBulkCharacter k x) k ∂(volume.prod volume)) := rfl
    rw [he,norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ ∫ k, ‖momentumSquare.indicator
          (fun k => m k*firstBulkCharacter k x) k‖ ∂(volume.prod volume) :=
        norm_integral_le_integral_norm _
      _ = _ := by
        congr 1
        ext k
        by_cases hk : k ∈ momentumSquare <;> simp [B,hk,norm_mul]

/-- Both external legs may be summed together absolutely. The envelope
is the product of their `ℓ¹` norms and a bounded slow covariance. -/
theorem firstBulkTwoSidedSlow_summable (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile) (hd : 2*D.d.1 ≤ 1) (x : ℤ × ℤ) :
    Summable (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
      ‖firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 z.1 *
        firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 z.2 *
        firstIntegrationSlowKernel D (x-z.1+z.2)‖) := by
  let a := firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0
  have ha := firstBulkExternalKernel_summable D.weights ζ _ (mul_pos (by norm_num) D.d.2) hd
  obtain ⟨C,hC,hbound⟩ := firstBulkFourierInverse_bounded _ (firstBulkSlowMultiplier_integrable D)
  have hp := (ha.mul_norm ha).mul_right C
  apply hp.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)

/-- The two external cutoffs cancel on the true slow Gaussian support.
This is equality of absolutely convergent lattice contractions, rather
than a pointwise formal multiplier cancellation. -/
theorem firstBulkTwoSidedSlow_reconstruction (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile) (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hmargin : 4*D.d.1+max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi)
    (x : ℤ × ℤ) :
    (∑' z : (ℤ × ℤ) × (ℤ × ℤ),
      firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 z.1 *
        firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 z.2 *
        firstIntegrationSlowKernel D (x-z.1+z.2)) = firstIntegrationSlowKernel D x := by
  let a := firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0
  have hs := (firstBulkTwoSidedSlow_summable D ζ hd x).of_norm
  rw [hs.tsum_prod,← hs.tsum_comm]
  have hi (v : ℤ × ℤ) :
      (∑' u, a u*a v*firstIntegrationSlowKernel D (x-u+v)) =
        a v*firstIntegrationSlowKernel D (x+v) := by
    have h := (firstBulkExternalKernel_reproduces_slow_of_smallRadius D ζ hd hsep hmargin (x+v)).mul_left (a v)
    convert h.tsum_eq using 1
    congr 1
    ext u
    have he : x-u+v = x+v-u := by abel
    rw [he]
    ring
  change (∑' v, ∑' u, a u*a v*firstIntegrationSlowKernel D (x-u+v)) = _
  simp_rw [hi]
  have h := firstBulkReflectedExternal_reproduces_slow D ζ hd hsep hmargin x
  have he := (Equiv.neg (ℤ × ℤ)).hasSum_iff.mpr h
  simpa only [Function.comp_def,Equiv.neg_apply,neg_neg,sub_neg_eq_add] using he.tsum_eq

end TiltedIsing.Impl.RG
