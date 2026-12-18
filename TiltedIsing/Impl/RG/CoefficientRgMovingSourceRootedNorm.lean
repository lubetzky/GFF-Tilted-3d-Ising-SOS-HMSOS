-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceRootedTaylor
import Mathlib.Tactic

/-! # Summing the two physical roots in the moving first step -/

public section

namespace TiltedIsing.Impl.RG

open Classical Grassmann Lozenge
open scoped BigOperators ENNReal

variable {ι : Type*} {C : FirstStepFamilyConstants}
variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
variable {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}

/-- A rooted pattern-tree bound with the actual moving activities gives
the marked norm of the moving first step, including its scalar sector.
The input root has mass at most one. The convolution profile pays the
output root uniformly in the output window (the proof of Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem movingFirstStepBulkKernel_markedNorm_le_of_rooted
    [LinearOrder FieldOccurrence]
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (a c : {x : ℝ // 0 < x}) (ρ : NNReal)
    (han : 2*a.val ≤ C.externalExponent) (ha₁ : 2*a.val ≤ 1)
    {R : ℝ} (hR : 0 < R)
    (hseries : ∀ J, MovingFirstStepSourceDoubleSummable Q K L T sites y R J)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation K.covariance K.weights y Cg u₀ W B)
    (hdet : ∀ p, movingSourceVertexMajorant Q K.weights (fun _ => ((ρ : ℝ) : ℂ)) p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T p).2.2 K.weights).det ≠ 0)
    {B₀ M : ℝ≥0∞}
    (hzero : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≤ B₀)
    (hrooted : ∀ root, firstTreePatternSeries
      (fun p : FirstSourceCombinedInput =>
        (rgPlanarPatternSupportFinset (firstSourceCombinedPattern p)).image firstTreePatchVertexEquiv)
      (firstStepFamilySourceCombinedSpatialActivity id L T K y a.val c.val
        (fun p => (movingSourceVertexMajorant Q K.weights (fun _ => ((ρ : ℝ) : ℂ)) p : ℂ)) W B)
      (firstStepFamilyEndpointEdges K (2*a.val)) root ≤ M) :
    firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L T sites y) a c ρ ≤
      B₀ + M * (1 + 36 * ENNReal.ofReal (Real.exp (2*a.val))) := by
  apply movingFirstStepBulkKernel_markedNorm_le_of_windowBounds
    Q K L T sites y hR hseries a c ρ hzero
  apply Filter.Eventually.of_forall
  intro window
  apply movingFirstStepMarkedWindowNorm_le_of_outputBounds Q K L T sites y a c ρ
  intro n root
  let support := fun p : FirstSourceCombinedInput =>
    (rgPlanarPatternSupportFinset (firstSourceCombinedPattern p)).image firstTreePatchVertexEquiv
  let activity := firstStepFamilySourceCombinedSpatialActivity id L T K y a.val c.val
    (fun p => (movingSourceVertexMajorant Q K.weights (fun _ => ((ρ : ℝ) : ℂ)) p : ℂ)) W B
  let k := firstStepFamilyEndpointEdges K (2*a.val)
  let weight := fun {r : ℕ} (p : Fin (r+1) → FirstSourceCombinedInput) =>
    firstTreePatternTupleWeight support activity k p
  let inputMark := fun {r : ℕ} (p : Fin (r+1) → FirstSourceCombinedInput) =>
    if root ∈ firstBulkTupleLocations p then (1 : ℝ≥0∞) else 0
  let outputMark := fun {r : ℕ} (p : Fin (r+1) → FirstSourceCombinedInput) =>
    ∑ v, ∑ x ∈ support (p v),
      firstStepFamilyCommonRootLeg K.weights (K.externalKernel y) C.externalExponent (2*a.val) root x
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' r : ℕ, (∑' p : Fin (r+1) → FirstSourceCombinedInput,
        weight p * (inputMark p + 2 * outputMark p)) / ((r+1).factorial : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro r
      rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum fun p =>
        movingFirstStepTaylorTuple_spatial_bound Q K L T y a.val c.val ρ
          a.property.le c.property.le ρ.property han ha₁ sites n root Cg u₀ W B hgram hdet ⟨r,p⟩
    _ = (∑' r : ℕ, (∑' p : Fin (r+1) → FirstSourceCombinedInput, weight p * inputMark p) /
          ((r+1).factorial : ℝ≥0∞)) +
        2 * (∑' r : ℕ, (∑' p : Fin (r+1) → FirstSourceCombinedInput, weight p * outputMark p) /
          ((r+1).factorial : ℝ≥0∞)) := by
      have he (r : ℕ) (p : Fin (r+1) → FirstSourceCombinedInput) :
          weight p * (inputMark p + 2 * outputMark p) =
            weight p * inputMark p + 2 * (weight p * outputMark p) := by ring
      simp only [he, div_eq_mul_inv, add_mul, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ M + 2 * (M * (18 * ENNReal.ofReal (Real.exp (2*a.val)))) := by
      apply add_le_add
      · exact firstBulkInputRootSeries_bound id activity k (firstStepFamilyEndpointEdges_symm K _)
          root M hrooted
      · exact mul_le_mul_of_nonneg_left
          (firstStepFamilyCommonOutputRootSeries_bound support activity k
            (firstStepFamilyEndpointEdges_symm K _) K.weights (K.externalKernel y)
            C.externalExponent (2*a.val) C.externalExponent_pos.le (K.external_summable y)
            root M hrooted) bot_le
    _ = _ := by ring

end TiltedIsing.Impl.RG
