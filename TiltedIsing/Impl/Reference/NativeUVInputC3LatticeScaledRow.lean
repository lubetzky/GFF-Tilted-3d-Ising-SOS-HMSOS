-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
public import TiltedIsing.Impl.RG.ReferencePlanarSampledRow
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkBounds
import Mathlib.Tactic

/-! # Uniform weighted sampling in the physical shell units

The proof of Lemma 5.49 [`lem:gaussian-uv-input`]. In the polynomial moment and the Gevrey
factor, measure positions in the units of the shell whose plateau is
being sampled. The resulting cost per leg is independent of the shell.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The physical sampler has a common weighted absolute row in
shell units. Both the two position moments and the spatial decay are
paid by the fixed Gevrey reserve of the sampler. -/
theorem nativeUVC3_f54ScaledRow_bound :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData) (j : ℕ) (κ : ℝ), 0 ≤ κ → κ ≤ c →
        let s := infraredScale D.shell j
        let k := (jetF54SamplingKernel D).kernel D.shell j
        ∀ x : ℝ × ℝ,
          (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
            (s • x) (s • rgIntegerDisplacement z)) *
            ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ B := by
  obtain ⟨C,c,hC,hc,H⟩ := jetCircularSampling_row_bound
  let β := c/2
  let A := 2 + 48 / β^4
  have hβ : 0 < β := half_pos hc
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨ENNReal.ofReal A * ENNReal.ofReal C,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    c/4,by positivity,?_⟩
  intro D j κ hκ hκc s k x
  let d := jetEnlargedSamplingRadius D j
  obtain ⟨hd,hvalid⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hsd : s ≤ d := by
    calc
      s ≤ 2*s := by linarith
      _ ≤ d := by
        simpa only [d, jetEnlargedSamplingRadius, one_mul, s] using
          mul_le_mul_of_nonneg_right (le_max_left 1 ‖jetAdaptedMomentumInverse D‖)
            (show 0 ≤ 2*s by positivity)
  have hr (z : ℤ × ℤ) :
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (s • x) (s • rgIntegerDisplacement z)) ≤
        ENNReal.ofReal A * ENNReal.ofReal (Real.exp (c * √(s * ‖x - rgIntegerDisplacement z‖))) := by
    rw [← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    let r := s * ‖x - rgIntegerDisplacement z‖
    let u := √r
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hur : u ^ 2 = r := Real.sq_sqrt (by unfold r; positivity)
    have hdist : dist (s • x) (s • rgIntegerDisplacement z) = r := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    unfold referenceUV_steinerEdgeWeight
    rw [hdist, ← hur]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
    change (1+u^2)^2 * Real.exp (2*κ*u) ≤ A * Real.exp (c*u)
    calc
      _ ≤ (A * Real.exp (β*u)) * Real.exp (2*κ*u) := by
        exact mul_le_mul_of_nonneg_right
          (referenceTorus_sq_one_add_sq_le_exp β hβ u hu) (Real.exp_pos _).le
      _ = A * Real.exp ((β+2*κ)*u) := by simp only [A, mul_assoc, ← Real.exp_add, add_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [β]; linarith) hu)) hA
  calc
    _ ≤ ∑' z : ℤ × ℤ, ENNReal.ofReal A *
        (‖k (x - rgIntegerDisplacement z)‖ₑ *
          ENNReal.ofReal (Real.exp (c * √(s * ‖x - rgIntegerDisplacement z‖)))) := by
      refine ENNReal.tsum_le_tsum fun z => (mul_le_mul' (hr z) le_rfl).trans_eq ?_
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul' le_rfl
      change _ ≤ ENNReal.ofReal C
      have hker : k = shellInverseFourierInterpolation (jetCircularSamplingCutoff d) := rfl
      rw [hker]
      exact H s d hs.le hsd hd (by linarith) c hc.le le_rfl x

private theorem scaledRootIntegral_le (s κ : ℝ) (k : ℝ × ℝ → ℂ) (hk : Measurable k)
    (B : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (s • x) (s • rgIntegerDisplacement z)) * ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ B) :
    (∫⁻ w : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (s • w) 0) * ‖k w‖ₑ) ≤ B := by
  let f (w : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (s • w) 0) * ‖k w‖ₑ
  have hf : Measurable f := by
    have h : Continuous (fun w : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (s • w) 0) := by
      unfold referenceUV_steinerEdgeWeight
      fun_prop
    exact h.measurable.ennreal_ofReal.mul hk.enorm
  change (∫⁻ w, f w) ≤ B
  rw [referencePlanar_lintegral_eq_cells f hf]
  have hvol : (volume : Measure (ℝ × ℝ)) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    simp
  refine (lintegral_mono fun x => ?_).trans_eq (show
    (∫⁻ _ in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, B) = B by
      rw [setLIntegral_const, hvol, mul_one])
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine le_trans (le_of_eq (tsum_congr fun z => ?_)) (hrow x)
  have hz : rgIntegerDisplacement (-z) = -rgIntegerDisplacement z := by
    ext <;> simp [rgIntegerDisplacement]
  simp only [f, Equiv.neg_apply, hz, ← sub_eq_add_neg, referenceUV_steinerEdgeWeight,
    dist_eq_norm, sub_zero, smul_sub]

/-- The legwise reconstruction in shell units has an absolute
per-leg cost, including the integral over the pinned root. -/
theorem nativeUVC3_sampledValue_scaledWeight_le (s κ : ℝ) (hκ : 0 ≤ κ)
    (k : ℝ × ℝ → ℂ) (hk : Measurable k) (B : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (s • x) (s • rgIntegerDisplacement z)) * ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ B)
    (n : ℕ) (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    (∑' y : RGAnchoredPositionTuple n,
      referencePlanar_steinerWeight κ (fun i => s • rgIntegerDisplacement (y.val i)) *
        ‖referencePlanar_sampledValue k μ y.val‖ₑ) ≤
      B^(n+1) * ∫⁻ u, referencePlanar_steinerWeight κ (fun i => s • u i) ∂μ.variation := by
  classical
  let X := Fin (n+1) → ℝ × ℝ
  let Y := RGAnchoredPositionTuple n
  let E (x y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (s • x) (s • y))
  let W (u : X) := referencePlanar_steinerWeight κ (fun i => s • u i)
  let R (w : ℝ × ℝ) := E w 0 * ‖k w‖ₑ
  let F (w : ℝ × ℝ) (u : X) (i : Fin (n+1)) (z : ℤ × ℤ) :=
    E (w + u i) (rgIntegerDisplacement z) * ‖k (w + u i - rgIntegerDisplacement z)‖ₑ
  let G (y : Y) (p : (ℝ × ℝ) × X) :=
    W p.2 * ∏ i, F p.1 p.2 i (y.val i)
  have hE : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      referenceUV_steinerEdgeWeight κ (s • p.1) (s • p.2)) := by
    unfold referenceUV_steinerEdgeWeight
    fun_prop
  have hW : Measurable W := (referencePlanar_steinerWeight_measurable κ).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul s)
  have hR : Measurable R := ((hE.comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal).mul hk.enorm
  have hG (y : Y) : Measurable (G y) := by
    apply (hW.comp measurable_snd).mul
    apply Finset.measurable_prod _
    intro i _
    have hi : Measurable (fun p : (ℝ × ℝ) × X => p.1 + p.2 i) :=
      measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)
    exact ((hE.measurable.comp (hi.prodMk measurable_const)).ennreal_ofReal).mul
      ((hk.comp (hi.sub_const _)).enorm)
  have hglue (w : ℝ × ℝ) (u : X) (y : Y) :
      referencePlanar_steinerWeight κ (fun i => s • rgIntegerDisplacement (y.val i)) ≤
        W u * ∏ i, E (w + u i) (rgIntegerDisplacement (y.val i)) := by
    have h := referencePlanar_steiner_glue κ hκ (s • w) (fun i => s • u i)
      (fun i => s • rgIntegerDisplacement (y.val i))
    have hdec : Classical.decEq (ℝ × ℝ) = (inferInstance : DecidableEq (ℝ × ℝ)) :=
      Subsingleton.elim _ _
    rw [hdec] at h
    simpa only [W, E, referencePlanar_steinerWeight, smul_add] using h
  have hgiven (w : ℝ × ℝ) (u : X) (hu : u 0 = 0) : (∑' y : Y, G y (w,u)) ≤ R w * (B^n * W u) := by
    have hroot : rgIntegerDisplacement (0 : ℤ × ℤ) = 0 := by
      ext <;> simp [rgIntegerDisplacement]
    rw [← (referencePlanar_anchoredEquiv n).tsum_eq]
    have hrow' (y : Fin n → ℤ × ℤ) :
        G ((referencePlanar_anchoredEquiv n) y) (w,u) =
          (W u * R w) * ∏ i, F w u i.succ (y i) := by
      unfold G
      rw [Fin.prod_univ_succ, ← mul_assoc]
      change W u * F w u 0 0 * _ = _
      have hy (i : Fin n) : ((referencePlanar_anchoredEquiv n) y).val i.succ = y i := rfl
      simp only [F, hu, hroot, add_zero, sub_zero, R, hy]
    simp only [hrow', ENNReal.tsum_mul_left]
    rw [show R w * (B^n * W u) = (W u * R w) * B^n by ac_rfl]
    apply mul_le_mul' le_rfl
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      referencePlanar_tsum_pi_prod_le n (fun i => F w u i.succ) (fun _ => B)
        (fun i => hrow (w+u i.succ))
  have hr : (∫⁻ w, R w) ≤ B := by
    simp only [R, E, smul_zero]
    exact scaledRootIntegral_le s κ k hk B hrow
  calc
    _ ≤ ∑' y : Y, ∫⁻ w, ∫⁻ u, G y (w,u) ∂μ.variation := by
      apply ENNReal.tsum_le_tsum
      intro y
      let a := referencePlanar_steinerWeight κ (fun i => s • rgIntegerDisplacement (y.val i))
      have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
      refine (mul_le_mul' le_rfl (referencePlanar_sampledValue_enorm_le k μ y.val)).trans ?_
      rw [← lintegral_const_mul' _ _ hat]
      refine lintegral_mono fun w => ?_
      rw [← lintegral_const_mul' _ _ hat]
      refine lintegral_mono fun u => ?_
      refine (mul_le_mul' (hglue w u y) le_rfl).trans_eq ?_
      rw [mul_assoc, ← Finset.prod_mul_distrib]
    _ = ∫⁻ w, ∫⁻ u, ∑' y : Y, G y (w,u) ∂μ.variation :=
      referencePlanar_tsum_iterated_lintegral μ.variation G hG
    _ ≤ ∫⁻ w, ∫⁻ u, R w * (B^n * W u) ∂μ.variation :=
      lintegral_mono fun w => lintegral_mono_ae (hpin.mono fun u hu => hgiven w u hu)
    _ = (∫⁻ w, R w) * (B^n * ∫⁻ u, W u ∂μ.variation) := by
      rw [← lintegral_mul_const _ hR]
      refine lintegral_congr fun w => ?_
      rw [lintegral_const_mul _ (hW.const_mul _), lintegral_const_mul _ hW]
    _ ≤ _ := (mul_le_mul' hr le_rfl).trans_eq (by ring)

end TiltedIsing.Impl.Reference
