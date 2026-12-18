-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchAssembly
import Mathlib.Tactic

/-! # Quantitative consequences of selected patch determinants

See the proof of Proposition 5.5 [`prop:fat_pattern`]; §5.3 [`sec:first-integration`]. These are explicitly conditional
assembly helpers: the patch construction must still supply the determinant
gain and coverage. Neither estimate is inserted into the patch carrier.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The exact modulus of `det K_I` is the product of the actual patch
determinant moduli. The identity complement has no cost. -/
theorem selectedPatchMatrix_norm_det_patches {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) :
    ‖(selectedPatchMatrix S w).det‖ = ∏ p : Fin t,
      ‖((selectedPatchMatrix S w).toSquareBlock S.patch (some p)).det‖ := by
  rw [selectedPatchMatrix_det_patches, norm_prod]

/-- Patch determinant lower bounds add in the exponent. This is the
finite determinant assembly in the proof of Proposition 5.5 [`prop:fat_pattern`], without assuming that
such patches have already been selected from every fat support. -/
theorem selectedPatchMatrix_gain_of_patch_gains {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (a : Fin t → ℝ)
    (ha : ∀ p, Real.exp (a p) ≤
      ‖((selectedPatchMatrix S w).toSquareBlock S.patch (some p)).det‖) :
    Real.exp (∑ p, a p) ≤ ‖(selectedPatchMatrix S w).det‖ := by
  rw [selectedPatchMatrix_norm_det_patches, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun p _ => ha p)

/-- A positive patch gain proves the nonvanishing needed by the source
division, rather than requiring nonvanishing separately. -/
theorem selectedPatchMatrix_det_ne_zero_of_gain {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (a : ℝ)
    (ha : Real.exp a ≤ ‖(selectedPatchMatrix S w).det‖) :
    (selectedPatchMatrix S w).det ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos a).trans_le ha)

/-- The exact finite determinant quotient following the identity-row
deletion. It uses the same actual `K_I` and `G_S` throughout. -/
theorem selectedPatchGreen_norm_det_eq_of_det_ne_zero {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (hK : (selectedPatchMatrix S w).det ≠ 0) :
    ‖(selectedPatchGreenMatrix S w).det‖ =
      ‖(selectedPatchResidualMatrix S w).det‖ / ‖(selectedPatchMatrix S w).det‖ := by
  have h := congrArg norm (selectedPatch_det_mul_green S w)
  rw [norm_mul] at h
  apply (eq_div_iff (norm_ne_zero_iff.mpr hK)).mpr
  simpa [mul_comm] using h

/-- The exponential suppression from a determinant gain and the actual
remaining-row count. This helper has distinct naming, so it does not
stand in for the source's geometric existence assertion. -/
theorem selectedPatchGreen_norm_det_le_of_gain {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (a : ℝ) (ha : Real.exp a ≤ ‖(selectedPatchMatrix S w).det‖) :
    ‖(selectedPatchGreenMatrix S w).det‖ ≤
      max 1 (3 * fatPatternGramConstant w) ^ Fintype.card S.Residual / Real.exp a := by
  rw [selectedPatchGreen_norm_det_eq_of_det_ne_zero S w
    (selectedPatchMatrix_det_ne_zero_of_gain S w a ha)]
  exact div_le_div₀ (by positivity) (selectedPatchResidual_det_le S w) (Real.exp_pos a) ha

/-- The transformed monomial has exactly the source determinant factor;
a proved gain supplies its nonvanishing. -/
theorem firstIntegrationSelectedPatch_exterior_of_gain {n t N : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (a : ℝ) (ha : Real.exp a ≤ ‖(selectedPatchMatrix S w).det‖)
    (b v : Fin n → Grassmann.GeneratorSpace N) (weight : ℂ) :
    weight • (ExteriorAlgebra.ιMulti ℂ n b * ExteriorAlgebra.ιMulti ℂ n v) =
      (weight / (selectedPatchMatrix S w).det) •
        (ExteriorAlgebra.ιMulti ℂ n
          (fun i => ∑ j, selectedPatchMatrix S w j i • b j) *
          ExteriorAlgebra.ιMulti ℂ n v) :=
  firstIntegrationSelectedPatch_exterior_of_det_ne_zero S w
    (selectedPatchMatrix_det_ne_zero_of_gain S w a ha) b v weight

end TiltedIsing.Impl.RG
