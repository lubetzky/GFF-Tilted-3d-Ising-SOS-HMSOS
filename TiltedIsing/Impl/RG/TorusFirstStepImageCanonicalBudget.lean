-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseMatch

/-! # The patch denominator in the marked image activity

The projected patch has the same determinant modulus as the canonical
planar patch. The normalized input scalar of the image majorant thus
retains the planar entropy gain (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped BigOperators Classical

/-- Projected regular patches retain the full planar determinant
gain for every unit twist. -/
theorem torusFirstStep_projectedCanonicalPatch_det_norm_eq
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    (hsmall : (rgPlanarPatternSize p.1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) :
    ‖(rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M p hi)
      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ =
      ‖(selectedPatchMatrix (firstTreeCanonicalInputData L M p).2.2 w).det‖ := by
  have hK := torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small F T hT L M p hi hsmall
    w y hy₀ hy₁ hy₂
  dsimp only at hK
  have hg (z : HexCoord) := rgTorusLocalTwistGauge_norm_eq_one y z hy₁ hy₂
  have hm : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  rw [hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    norm_mul, norm_mul, norm_prod, norm_prod]
  have hb (i : Fin (firstTreeCanonicalInputData L M p).1) :
      ‖(if (firstTreeCanonicalInputData L M p).2.2.patch i = none then 1 else
        (torusFirstStepModeGauge y)⁻¹ * (rgTorusLocalTwistGauge y
          (torusFirstStepModeCoordinates ((firstTreeCanonicalInputData L M p).2.2.black i)))⁻¹)‖ =
          1 := by
    split <;> simp only [norm_one, norm_mul, norm_inv, hm, hg, inv_one, one_mul]
  have hv (i : Fin (firstTreeCanonicalInputData L M p).1) :
      ‖(if (firstTreeCanonicalInputData L M p).2.2.patch i = none then 1 else
        rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates
          ((firstTreeCanonicalInputData L M p).2.2.white i - honeycombOffset 2)))‖ = 1 := by
    split <;> simp only [norm_one, hg]
  simp only [hb, hv, Finset.prod_const_one, one_mul, mul_one]

/-- After taking moduli, the canonical word phase and the two orientation
signs leave exactly the coefficient divided by the planar determinant. -/
theorem torusFirstStep_projectedCanonicalInputScalar_norm_eq
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    (hsmall : (rgPlanarPatternSize p.1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) :
    let D := firstTreeCanonicalInputData L M p
    let K := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M p hi)
      (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let coeff := firstTreeCanonicalInputCoefficient Q w y p
    ‖((-1 : ℂ) ^ D.1 * firstTreeCanonicalWordPhase L M p) *
        (((-1 : ℂ) ^ rgPlanarPatternSize p.1 * coeff) / K.det)‖ =
      ‖coeff‖ / ‖(selectedPatchMatrix D.2.2 w).det‖ := by
  intro D K coeff
  have hdet : ‖K.det‖ = ‖(selectedPatchMatrix D.2.2 w).det‖ :=
    torusFirstStep_projectedCanonicalPatch_det_norm_eq F T hT L M p hi hsmall w y hy₀ hy₁ hy₂
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    firstTreeCanonicalWordPhase_norm, hdet, mul_one]

end TiltedIsing.Impl.RG
