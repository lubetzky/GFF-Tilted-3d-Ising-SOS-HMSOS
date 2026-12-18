-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusLog
public import TiltedIsing.Impl.RG.GrassmannGaussianAddition
import Mathlib.Tactic

/-! # Exact band splitting before logarithmic localization

The cutoff-independent shell map follows algebraically
from additivity of the normalized band. Surviving probe values are
kept fixed under the two integrated Gaussian copies.
-/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Splitting the normalized covariance at an intermediate scale is
exact on the common probe-mode carrier. -/
theorem referenceUV_bandCovariance_split (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ) :
    -referenceUV_bandCovariance L hL h N M =
      -referenceUV_bandCovariance L hL h k M + -referenceUV_bandCovariance L hL k N M := by
  classical
  ext i j
  simp only [referenceUV_bandCovariance, Matrix.neg_apply, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> ring

/-- The normalized partition moment is the same after the fast field
is split into two independent Gaussian copies. The interaction and all
source insertions use the sum of those fields and the same survivors. -/
theorem referenceUV_torusMoment_splitBand (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ)
    {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (vHat : (ℤ × ℤ) → ℂ) (r : ℕ) (directions : List (Bool × (ℤ × ℤ))) :
    referenceUV_torusMoment L hL h N M P vHat r directions =
      (r.factorial : ℂ)⁻¹ • externalCovarianceFunctional
        (firstStepGaussianAdditionDirectSumCovariance
          (-referenceUV_bandCovariance L hL h k M) (-referenceUV_bandCovariance L hL k N M))
        (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap _ d)
          (referenceUV_externalSubstitution P
            (referenceDensityTorusInteraction L hL M 1 vHat ^ r *
              (directions.map (fun a => referenceDensityTorusDensityFourier L hL M a.1 a.2)).prod))) := by
  rw [referenceUV_torusMoment, referenceUV_bandCovariance_split L hL h k N M,
    firstStepGaussianAddition_external]

end TiltedIsing.Impl.RG
