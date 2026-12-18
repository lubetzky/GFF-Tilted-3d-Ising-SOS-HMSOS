-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardNativeInteraction
public import TiltedIsing.Impl.RG.ReferenceLatticeWardCarrierModulation
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import TiltedIsing.Impl.RG.ReferenceLatticeNormalizationDictionary
import Mathlib.Tactic

/-! # The ordinary exponential read in Ward coordinates

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. The nilpotent exponential transports the
actual native ordinary interaction and preserves the order of any
finite labelled insertion multiplied on its right.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- For any native insertion on the finite UV carrier, the transported
ordinary exponential and full Gaussian give the Ward insertion.
The transformed argument retains its original product order. -/
theorem packet7C3WardCarrierGaussian_read_exp
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ)
    (Z : Alg (irDim (gmt20NativeUVRadius N) L)) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let b := gmt20NativeUVRadius N
    let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
      (gmt20NativeUVBareColourMap (irDim b L))
    let V := gmt20NativeUVVertex P packet7C3UVProfile v g L N
    gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D) (F (expTrunc V * Z)) =
      referenceLatticeCarrierWardInsertion D (g / (P.discriminant : ℂ))
        (gmt20NativeUVTransfer v L) (F Z) := by
  intro P D b F V
  have hV : scalarPart V = 0 := by
    have h := scalarPart_nativeUVExponent P packet7C3UVProfile v g L N
    rw [scalarPart_substitute] at h
    exact h
  have hVertex : F V = referenceLatticeCarrierInteraction D (g / (P.discriminant : ℂ))
      (gmt20NativeUVTransfer v L) :=
    packet7C3WardCarrierFieldMap_nativeVertex G hχ v g L hL hB N
  have hExp : F (expTrunc V) = IsNilpotent.exp (F V) := by
    rw [expTrunc_eq_exp hV]
    exact (isNilpotent_of_scalarPart_eq_zero hV).map_exp F
  rw [map_mul, hExp, hVertex, referenceLatticeCarrierWardInsertion, grassmannExp_eq_nilpotent_exp,
    ← referenceLatticeCarrierFullKernel_inv_transpose,
    gaussianCovarianceFunctional_eq_gaussianExpectation, gaussianExpectationLinearMap_apply]

end TiltedIsing.Impl.Reference
