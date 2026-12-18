-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLineDisplacement
public import TiltedIsing.Impl.RG.JetKernelOneStepAdaptedSampling
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import TiltedIsing.Impl.RG.RenormalizedTreeCutoffMatching
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-! # Cutoff differences for a displaced retained source leg -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ContDiff FourierTransform

private theorem adaptedCutoff_compact (D : AdaptedInfraredCutoffData) (j : ℕ) :
    HasCompactSupport (jetAdaptedExternalCutoff D j) := by
  let R := ‖D.A.symm.toContinuousLinearMap‖ * (4 * infraredScale D.shell j)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R)
  intro q hq
  have hcut : renormalizedExternalCutoff D.shell j (D.A q) ≠ 0 := hq
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
    _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
      D.A.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ R := mul_le_mul_of_nonneg_left
      ((momentumProductNorm_le _).trans
        (renormalizedExternalCutoff_euclidean_support D.shell j _ hcut).le) (norm_nonneg _)

/-- First spatial derivatives of the actual adapted external cutoff kernel
have decay with amplitude of order (s^3), one power of scale beyond
the unshifted cutoff kernel (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem jetAdaptedExternalCutoff_inverse_firstPartials_decay (D : AdaptedInfraredCutoffData) :
    ∃ P c : ℝ, 0 < P ∧ 0 < c ∧
      ∀ (j : ℕ) (a b : ℕ), a + b = 1 → ∀ x : ℝ × ℝ,
        let s := infraredScale D.shell j
        ‖shellMultiPartial (shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j))
          (a, b) x‖ ≤ P * s ^ 3 * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (1 / 2 : ℝ) • D.A.toContinuousLinearMap
  let f : ℝ × ℝ → ℂ := fun q => infraredExternalCutoffProfile (L q)
  obtain ⟨hχ, A, B, hA, hB, hjet⟩ := isGevreyTwo_ofReal infraredExternalCutoffProfile_gevreyTwo
  let χ : ℝ × ℝ → ℂ := fun q => infraredExternalCutoffProfile q
  have hf : ContDiff ℝ ∞ f := hχ.comp L.contDiff
  let R := 4 * max ‖D.A.symm.toContinuousLinearMap‖ 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hsupport : Function.support f ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
    intro q hq
    have hχq : L q ∈ Function.support χ := by
      exact hq
    have hL : ‖L q‖ ≤ 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using infraredExternalCutoffProfile_support hχq
    have he : D.A.symm (L q) = (1 / 2 : ℝ) • q := by
      change D.A.symm ((1 / 2 : ℝ) • D.A q) = _
      rw [map_smul, D.A.symm_apply_apply]
    have hn := D.A.symm.toContinuousLinearMap.le_opNorm (L q)
    change ‖D.A.symm (L q)‖ ≤ _ at hn
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hn
    rw [Metric.mem_closedBall, dist_zero_right]
    have hb := hn.trans (mul_le_mul_of_nonneg_left hL
      (norm_nonneg D.A.symm.toContinuousLinearMap))
    have hm := le_max_left ‖D.A.symm.toContinuousLinearMap‖ (1 : ℝ)
    dsimp [R]
    linarith
  let B' := B * (‖L‖ + 1)
  have hB' : 0 < B' := by dsimp [B']; positivity
  have hj (q : ℝ × ℝ) (a b : ℕ) :
      ‖shellMultiPartial f (a, b) q‖ ≤ A * B' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
    refine (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hf.contDiffOn q
      (Set.mem_univ q) a b).trans ?_
    change ‖iteratedFDeriv ℝ (a + b) (χ ∘ L) q‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hχ q (by simp)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ (a + b) χ (L q)‖ * ‖L‖ ^ (a + b) := by
        simpa using (iteratedFDeriv ℝ (a + b) χ (L q)).norm_compContinuousLinearMap_le
          (fun _ : Fin (a + b) => L)
      _ ≤ (A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) * ‖L‖ ^ (a + b) :=
        mul_le_mul_of_nonneg_right (hjet _ _) (by positivity)
      _ = A * (B * ‖L‖) ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
        rw [mul_pow]
        ring
      _ ≤ _ := by dsimp [B']; gcongr; exact le_add_of_nonneg_right zero_le_one
  let Q := Real.sqrt (2 * Real.pi * Real.sqrt 2)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨Cx, cx, hCx, hcx, hx⟩ :=
    shellRescaled_momentumPower_uniform_fourier_decay R A B' hR hA hB' 1 0
  obtain ⟨Cy, cy, hCy, hcy, hy⟩ :=
    shellRescaled_momentumPower_uniform_fourier_decay R A B' hR hA hB' 0 1
  let P := ((2 * Real.pi) ^ 2)⁻¹ * max Cx Cy
  let c := min cx cy / Q
  have hP : 0 < P := mul_pos (by positivity) (lt_of_lt_of_le hCx (le_max_left _ _))
  have hc : 0 < c := div_pos (lt_min hcx hcy) hQ
  refine ⟨P, c, hP, hc, ?_⟩
  intro j a b hab x s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let g := jetAdaptedExternalCutoff D j
  have hg : ContDiff ℝ ∞ g :=
    (renormalizedExternalCutoff_contDiff D.shell j).comp D.A.toContinuousLinearMap.contDiff
  have hgf (q : ℝ × ℝ) : g (s • q) = f q := by
    change (infraredExternalCutoffProfile ((2 * s)⁻¹ • D.A (s • q)) : ℂ) =
      (infraredExternalCutoffProfile (L q) : ℂ)
    rw [map_smul, smul_smul]
    change (infraredExternalCutoffProfile (((2 * s)⁻¹ * s) • D.A q) : ℂ) = _
    rw [show (2 * s)⁻¹ * s = 1 / 2 by field_simp]
    rfl
  have hcomp : HasCompactSupport g := adaptedCutoff_compact D j
  change ‖shellMultiPartial (shellInverseFourierInterpolation g) (a, b) x‖ ≤ _
  rw [shellInverseFourierInterpolation_multiPartial hg hcomp,
    shellInverseFourierInterpolation_momentum_rescale _ s hs]
  simp_rw [hgf]
  rw [hab]
  have cmp (C d : ℝ) (hC : C ≤ max Cx Cy) (hd : min cx cy ≤ d) :
      (((2 * Real.pi) ^ 2)⁻¹ * C) * s ^ 3 *
        Real.exp (-(d / Q) * Real.sqrt (s * momentumNorm x)) ≤
        P * s ^ 3 * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
    apply mul_le_mul _ _ (Real.exp_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity)) (by positivity)
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg (div_le_div_of_nonneg_right hd hQ.le))
        (Real.sqrt_nonneg _)
  rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (infrared_scaledInverse_bound hCx hcx (hx f hf hsupport hj) s hs 3 x).trans
      (cmp Cx cx (le_max_left _ _) (min_le_left _ _))
  · exact (infrared_scaledInverse_bound hCy hcy (hy f hf hsupport hj) s hs 3 x).trans
      (cmp Cy cy (le_max_right _ _) (min_le_right _ _))

/-- The difference between evaluations at two sites on the actual low-field
space is the signed sampling series using the same adapted cutoff at both
sites (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem JetLowFunction.samplingDifference_adapted
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α) (D : AdaptedInfraredCutoffData)
    (j : ℕ) (hR : R ≤ Real.pi)
    (hmargin : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi)
    (hφ : ∀ᵐ q ∂φ.spectralMeasure, q ∈ jetAdaptedLowRegion D j) (z u : ℂ) :
    let K := shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j)
    HasSum (fun y : Fin 2 → ℤ =>
      (K ((z.re, z.im) - ((y 0 : ℝ), (y 1 : ℝ))) -
        K ((u.re, u.im) - ((y 0 : ℝ), (y 1 : ℝ)))) *
        φ.value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ)) (φ.value z - φ.value u) := by
  intro K
  simpa only [sub_mul] using (φ.sampling_adapted D j hR hmargin hφ z).sub
    (φ.sampling_adapted D j hR hmargin hφ u)

/-- A displaced retained leg, represented by the inverse transform of the
actual adapted cutoff, has a summable first difference. The weighted lattice
cost gains one scale power times the displacement (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem jetAdaptedExternalCutoff_inverse_weightedDifference (D : AdaptedInfraredCutoffData) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (j : ℕ) (u : ℤ × ℤ),
      let s := infraredScale D.shell j
      let K := shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j)
      let F (x : ℤ × ℤ) := K (rgIntegerDisplacement (x + u)) - K (rgIntegerDisplacement x)
      Summable (fun x : ℤ × ℤ =>
        Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (rgIntegerDisplacement x))) * ‖F x‖) ∧
      infraredWeightedL1 s c F ≤ C * s * ‖jetShellSite u‖ *
        Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖)) := by
  obtain ⟨P, c, hP, hc, hpoint⟩ := jetAdaptedExternalCutoff_inverse_firstPartials_decay D
  obtain ⟨B, hB, hsum⟩ := sourceShellRow_weightedDifference_of_fderiv c
    D.shell.dStar.val hc D.shell.dStar.property
  refine ⟨2 * B * P, c, by positivity, hc, ?_⟩
  intro j u s K F
  let g := jetAdaptedExternalCutoff D j
  let e := Complex.equivRealProdCLM
  let f : ℂ → ℂ := K ∘ e
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg : ContDiff ℝ ∞ g :=
    (renormalizedExternalCutoff_contDiff D.shell j).comp D.A.toContinuousLinearMap.contDiff
  have hcomp := adaptedCutoff_compact D j
  have hK : Differentiable ℝ K := by
    let FT := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
      momentumPairingCLM.toLinearMap₁₂ g
    have hFT : Differentiable ℝ FT := VectorFourier.differentiable_fourierIntegral momentumPairingCLM
      (hg.continuous.integrable_of_hasCompactSupport hcomp)
      (infrared_compact_first_moment hg.continuous hcomp)
    have heq : K = fun z : ℝ × ℝ =>
        (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • FT (-z.1 / (2 * Real.pi), -z.2 / (2 * Real.pi)) := by
      funext z
      exact shellInverseFourierInterpolation_eq_scaledFourierIntegral g z
    rw [heq]
    have hmap : Differentiable ℝ (fun z : ℝ × ℝ =>
        (-z.1 / (2 * Real.pi), -z.2 / (2 * Real.pi))) := by fun_prop
    exact (hFT.comp hmap).const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)
  have hderiv (z : ℂ) :
      ‖fderiv ℝ f z‖ ≤ (2 * P * s ^ 3) * Real.exp (-c * Real.sqrt (s * ‖z‖)) := by
    let M := P * s ^ 3 * Real.exp (-c * Real.sqrt (s * ‖z‖))
    have hCoord (a b : ℕ) (hab : a + b = 1) :
        ‖shellMultiPartial K (a, b) (e z)‖ ≤ M := by
      have h := hpoint j a b hab (z.re, z.im)
      change ‖shellMultiPartial K (a, b) (z.re, z.im)‖ ≤
        P * s ^ 3 * Real.exp (-c * Real.sqrt (s * momentumNorm (z.re, z.im))) at h
      rwa [jetKernelOneStep_momentumNorm] at h
    have hop : ‖fderiv ℝ f z‖ ≤ 2 * M := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      dsimp only [f]
      rw [fderiv_comp z (hK (e z)) (e.differentiable z)]
      simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply]
      have he := shellInverseFourierInterpolation_jet_fderiv_apply hg hcomp 0 0 (e z) (e v)
      change fderiv ℝ K (e z) (e v) = _ at he
      change ‖fderiv ℝ K (e z) (e v)‖ ≤ _
      rw [he]
      change ‖v.re • shellMultiPartial K (1, 0) (e z) +
        v.im • shellMultiPartial K (0, 1) (e z)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (add_le_add
        (mul_le_mul (Complex.abs_re_le_norm v) (hCoord 1 0 rfl) (norm_nonneg _) (norm_nonneg v))
        (mul_le_mul (Complex.abs_im_le_norm v) (hCoord 0 1 rfl) (norm_nonneg _) (norm_nonneg v))).trans_eq
        (by ring)
    exact hop.trans_eq (by dsimp [M]; ring)
  have h := hsum s (2 * P * s ^ 3) hs (infraredScale_le_dStar D.shell j) (by positivity)
    f (hK.comp e.differentiable) hderiv u
  have hF (x : ℤ × ℤ) : f (jetShellSite x + jetShellSite u) - f (jetShellSite x) = F x := by
    have he : e (jetShellSite x + jetShellSite u) = rgIntegerDisplacement (x + u) := by
      rw [map_add]
      change rgIntegerDisplacement x + rgIntegerDisplacement u = _
      ext <;> simp [rgIntegerDisplacement, Int.cast_add]
    change K (e (jetShellSite x + jetShellSite u)) - K (e (jetShellSite x)) = F x
    rw [he]
    rfl
  dsimp only at h
  simp only [hF] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  field_simp

/-! ## Statement

The adapted chart is fixed before the derivative and weighted difference
constants. The scale and lattice displacement are arbitrary. The projected
leg uses the exact low-field cutoff. Its two evaluations differ by the
displayed signed sampling series. The weighted difference gains one scale
power and displays the displacement factor needed in the tree sum.
-/

end TiltedIsing.Impl.RG
