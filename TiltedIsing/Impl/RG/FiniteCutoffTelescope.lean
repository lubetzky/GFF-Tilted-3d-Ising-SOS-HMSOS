-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
public import TiltedIsing.Impl.RG.GrassmannGaussianAddition
import Mathlib.Tactic

/-! # Finite-cutoff telescope: first covariance split

Proof groundwork for the finite-period identity needed by the finite-cutoff comparison
(the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]). The full finite-cutoff covariance splits exactly into the ultraviolet
covariance with the scale-zero subtraction and the initial infrared covariance. This is the
first Wick split; it does not assert the cumulant telescope through the absorbed shells.
-/

@[expose] public section

open TiltedIsing.Impl.Reference
open GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.Reference

noncomputable section

/-- The initial scale-zero covariance on the same mode carrier as the finite ultraviolet model.
It is the scale-zero subtraction in `gmt20NativeUVCovariance`, viewed as a separate Wick block
(GMT20 (6.6); §5.7.1 [`sec:sharp-source-flow`]). -/
def gmt20NativeScaleZeroCovariance (P : GMT20Parameters) (c L : ℝ) (N : ℤ) :
    Fin (irDim (gmt20NativeUVRadius N) L) → ℂ := fun i =>
  let a := (irEquiv (gmt20NativeUVRadius N) L).symm i
  (L : ℂ) ^ 2 * (P.irCutoff c 0 (adaptedMode L a.1.1) : ℂ) /
    P.dispersion a.2 (P.modeMomentum L a.1.1)

/-- Pointwise exact first covariance split for the finite-cutoff Gaussian: the full ultraviolet
cutoff is the `N`-scale covariance plus the scale-zero covariance. This is an algebraic identity
on the common finite mode carrier; the remaining cumulant telescope must still prove compatibility
of the successive Wick integrations and the absorbed shells. -/
theorem gmt20NativeFullCovariance_eq_uv_add_scaleZero
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c L : ℝ) (N : ℤ)
    (i : Fin (irDim (gmt20NativeUVRadius N) L)) :
    gmt20NativeFullCovariance P χUV L N i =
      gmt20NativeUVCovariance P χUV c L N i + gmt20NativeScaleZeroCovariance P c L N i := by
  simp only [gmt20NativeFullCovariance, gmt20NativeUVCovariance,
    gmt20NativeScaleZeroCovariance, div_eq_mul_inv, Complex.ofReal_sub]
  ring

/-- The finite full Gaussian expectation is the two-copy expectation of its UV and scale-zero
blocks (§5.7.1 [`sec:sharp-source-flow`]; GMT20 (6.6)). This specializes the repository's finite Gaussian-addition
identity to the exact covariance split. The later adapter to `partialWick`, mode restriction,
and the successive normalized shells is a separate obligation. -/
theorem gmt20NativeFullGaussian_expectation_eq_twoCopy
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c L : ℝ) (N : ℤ)
    (F : TiltedIsing.Impl.Grassmann.Algebra (irDim (gmt20NativeUVRadius N) L)) :
    TiltedIsing.Impl.RG.gaussianCovarianceFunctional
        (Matrix.diagonal (gmt20NativeFullCovariance P χUV L N)) F =
      TiltedIsing.Impl.RG.gaussianCovarianceFunctional
        (TiltedIsing.Impl.RG.firstStepGaussianAdditionDirectSumCovariance
          (Matrix.diagonal (gmt20NativeUVCovariance P χUV c L N))
          (Matrix.diagonal (gmt20NativeScaleZeroCovariance P c L N)))
        (ExteriorAlgebra.map
          (TiltedIsing.Impl.RG.firstStepGaussianAdditionFieldMap
            (irDim (gmt20NativeUVRadius N) L)) F) := by
  have hcov : Matrix.diagonal (gmt20NativeFullCovariance P χUV L N) =
      Matrix.diagonal (gmt20NativeUVCovariance P χUV c L N) +
        Matrix.diagonal (gmt20NativeScaleZeroCovariance P c L N) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq, Matrix.add_apply] using
        gmt20NativeFullCovariance_eq_uv_add_scaleZero P χUV c L N i
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hcov]
  exact TiltedIsing.Impl.RG.firstStepGaussianAddition _ _ F

/-- The absorbed shell is the difference of the two cutoff multipliers in the current field
normalization, with common denominator `1 + z χ_j`. This checks the one-step covariance factor
against GMT17 (6.45); the product of successive field normalizations and Wick composition are still
needed for the full finite-period cumulant identity. -/
theorem absorbedShell_eq_currentlyNormalizedCutoffDifference
    (P : GMT20Parameters) (c : ℝ) (j : ℕ) (z : ℂ) (q : ℝ × ℝ) :
    P.absorbedShell c j z q =
      (1 + z) * (P.irCutoff c j q : ℂ) / (1 + z * (P.irCutoff c j q : ℂ)) -
        (1 + z) * (P.irCutoff c (j + 1) q : ℂ) /
          (1 + z * (P.irCutoff c j q : ℂ)) := by
  simp only [GMT20Parameters.absorbedShell, GMT20Parameters.irShell, Complex.ofReal_sub]
  ring

end
end TiltedIsing.Impl.Reference
