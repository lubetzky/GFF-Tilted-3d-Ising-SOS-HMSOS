-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalCumulants
import Mathlib.Tactic

/-! # Paying the spatial reserve in the actual canonical fat activity

See the proof of Proposition 5.12 [`prop:conditional-first-step`]. Half the proved negative fat margin pays internal
nearest-neighbor geometry. Inactive coefficients contribute exactly
zero, without a nonvanishing determinant assumption for inactive data.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge

/-- The actual fat node, including its geometric reserve, is dominated
by the admissible fat activity at half the pressure. This helper
requires only the active bare-envelope estimate that the ordered
parameter theorem supplies; inactive coefficients are handled here. -/
theorem firstTreeCanonicalFatActivity_le_of_envelope
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius nodeExponent a c pressure : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hreserve : 12*a ≤ pressure/4) (P : RGPlanarPattern)
    (hbound : Q.planarFatPart P ≠ 0 →
      firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T (P,true)).2.2
        D ζ radius nodeExponent (2*Real.exp 1*c)
          (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B ≤
            Real.exp ((-pressure/2)*(rgPlanarPatternSize P : ℝ))) :
    firstTreeCanonicalNodeActivity Q L T D twist ζ radius nodeExponent a c W B (P,true) ≤
      firstTreeFatPatternActivity F β ξ (pressure/2) P := by
  by_cases hactive : Q.planarFatPart P = 0
  · have hc : firstTreeCanonicalInputCoefficient Q D.weights twist (P,true) = 0 := by
      simp [firstTreeCanonicalInputCoefficient,hactive]
    simp [firstTreeCanonicalNodeActivity,hc,firstTreePaddedPatchEnvelope]
  · have hfat := Q.planar_fat_support P hactive
    rw [firstTreeFatPatternActivity,if_pos hfat]
    apply ENNReal.ofReal_le_ofReal
    change _*Real.exp (12*a*(rgPlanarPatternSize P : ℝ)) ≤ _
    apply (mul_le_mul_of_nonneg_right (hbound hactive) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hreserve
      (Nat.cast_nonneg (rgPlanarPatternSize P) : (0 : ℝ) ≤ rgPlanarPatternSize P)
    nlinarith

/-- The thin geometric reserve is absorbed by one fixed enlargement
of the node constant, before any temperature or input-order sum. -/
theorem firstTreeCanonicalThinActivity_le_of_envelope
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius nodeExponent a c K : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (P : RGPlanarPattern)
    (hbound : firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T (P,false)).2.2
      D ζ radius nodeExponent (2*Real.exp 1*c)
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) W B ≤
          (K*rgFermionThinRate F β)^(2*rgPlanarPatternSize P)) :
    firstTreeCanonicalNodeActivity Q L T D twist ζ radius nodeExponent a c W B (P,false) ≤
      firstTreeThinPatternActivity F β (K*Real.exp (6*a)) P := by
  apply ENNReal.ofReal_le_ofReal
  change _*Real.exp (12*a*(rgPlanarPatternSize P : ℝ)) ≤ _
  apply (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le).trans_eq
  have he : Real.exp (12*a*(rgPlanarPatternSize P : ℝ)) =
      Real.exp (6*a)^(2*rgPlanarPatternSize P) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he,← mul_pow]
  congr 1
  ring

end TiltedIsing.Impl.RG
