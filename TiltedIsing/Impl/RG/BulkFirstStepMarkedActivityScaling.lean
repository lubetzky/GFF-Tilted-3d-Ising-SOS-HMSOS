-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepTaylorInputs
public import TiltedIsing.Impl.RG.FirstSourcesSpatialCumulants
import Mathlib.Tactic

/-! # Exact positive Taylor scaling of the spatial input activities

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Taylor envelopes multiply the actual coefficient
norms; the selected-matrix determinant and all occurrence budgets stay
unchanged, including at zero pure-source envelope.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- A scalar multiplier acts homogeneously on the actual spatial
activity, retaining the selected determinant. -/
theorem firstBulkSpatialActivity_mul {P : Type*}
    (input : P → FirstSourceCombinedInput)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius nodeExponent a c : ℝ)
    (coefficient factor : P → ℂ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (p : P) :
    firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c
      (fun p => factor p*coefficient p) W B p =
    ENNReal.ofReal ‖factor p‖ * firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c
      coefficient W B p := by
  unfold firstSourceCombinedSpatialActivity firstTreePaddedPatchEnvelope
  rw [mul_div_assoc,norm_mul]
  simp only [mul_assoc,ENNReal.ofReal_mul (norm_nonneg _)]

/-- The original labelled-tree weight is homogeneous separately in
all original vertices, before any rooting or loss of labels. -/
theorem firstBulkPatternTupleWeight_mul {P X : Type*} {r : ℕ}
    (support : P → Finset X) (activity factor : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (p : Fin (r+1) → P) :
    firstTreePatternTupleWeight support (fun p => factor p*activity p) k p =
      (∏ v, factor (p v))*firstTreePatternTupleWeight support activity k p := by
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  simp only [Finset.prod_mul_distrib,mul_assoc,Finset.mul_sum]

/-- The sum of physical source multi-indices reproduces exactly the
positive spatial tree weight at constant source rho, without a
strict-positivity assumption on the radius. -/
theorem firstBulkSpatialTupleTaylor_hasSum
    {P : Type*} {r : ℕ} (input : P → FirstSourceCombinedInput)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius nodeExponent a c : ℝ)
    (coefficient : P → ℂ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (p : Fin (r+1) → P) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (k : HexVertex → HexVertex → ℝ≥0∞) :
    (∑' m, ENNReal.ofReal (firstBulkTupleTaylorCoefficient (input ∘ p) m*
      ρ^firstBulkSourceDegree m) * firstTreePatternTupleWeight
        (fun p => (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
          firstTreePatchVertexEquiv)
        (firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c coefficient W B) k p) =
    firstTreePatternTupleWeight
      (fun p => (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
        firstTreePatchVertexEquiv)
      (firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c
        (fun p => (firstSourceInputMajorant ρ (input p) : ℂ)*coefficient p) W B) k p := by
  rw [ENNReal.tsum_mul_right]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m => show 0 ≤ firstBulkTupleTaylorCoefficient (input ∘ p) m*ρ^firstBulkSourceDegree m from
      mul_nonneg (firstBulkTaylorCoefficient_nonneg _ _ _) (pow_nonneg hρ _))
    (firstBulkTupleTaylorCoefficient_hasSum (input ∘ p) ρ hρ).summable,
    (firstBulkTupleTaylorCoefficient_hasSum (input ∘ p) ρ hρ).tsum_eq]
  have he : firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c
      (fun p => (firstSourceInputMajorant ρ (input p) : ℂ)*coefficient p) W B =
      fun p => ENNReal.ofReal (firstSourceInputMajorant ρ (input p))*
        firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c coefficient W B p := by
    funext p
    rw [firstBulkSpatialActivity_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (firstSourceInputMajorant_nonneg hρ _)]
  rw [he,firstBulkPatternTupleWeight_mul,ENNReal.ofReal_prod_of_nonneg
    (fun v _ => firstSourceInputMajorant_nonneg hρ _)]
  rfl

end TiltedIsing.Impl.RG
