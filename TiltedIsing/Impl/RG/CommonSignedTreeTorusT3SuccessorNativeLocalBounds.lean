-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMatchedField
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorSharedDictionary
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryHistory
import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
import TiltedIsing.Impl.RG.CriticalFlowPhysicalWickStep

/-! # Reality and local bounds for the corrected native history -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Weak51

/-- The fixed cutoff correction preserves the signed reality of the
outer interaction. It uses the even difference of the two cutoffs and
reflection of the same moving dispersion. -/
theorem physicalT3_nativeEndpoint_physicalReal_of_outerReal
    (O : AdaptedInfraredCutoffData) (U : JetKernel O.shell.p) (hU : U.PhysicalReal) :
    (physicalNativeUVBulkKernel O U).PhysicalReal := by
  let g : SourceRGNormalizedShells := fun _ => movingNativeCorrectionSymbol O
  change (sourceRGGaussianStep O g 0 U).PhysicalReal
  refine sourceRGGaussianStep_physicalReal_of_reflect O 0 g (fun w q => ?_) U hU
  have hNative : nativeAdaptedInfraredCutoff (movingNativeChart O) 0 (-q) =
      nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q :=
    adaptedInfraredCutoff_even (physicalNativeShellChart (movingNativeChart O)) 0 q
  change movingNativeCorrectionSymbol O (criticalFermiExchange w) (-q) =
    star (movingNativeCorrectionSymbol O w q)
  simp only [movingNativeCorrectionSymbol, movingNativeCorrectionNumerator,
    adaptedInfraredCutoff_even, hNative, criticalLocalDispersion_reflect, Complex.star_def,
    map_div₀, Complex.conj_ofReal]

/-- The matched local bound applies in the actual native engineering
units on every prefix supplied by the bulk dictionary. At shell j the
dictionary supplies enough information to control the locals at j+1. -/
theorem physicalT3_nativeLocalMagnitude_le_of_matchedSeed_and_dictionary
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (K : PosWord → Raw) (J : ℕ)
    {κFlow ρFlow C r : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput (physicalNativeShellChart A) κFlow ρFlow)
    (hCausal : O.FlowIsCausal) (hV : V.PhysicalReal) (hSeed : O.initialInteraction = V)
    (hUniform : O.UniformBounds C r) (hr : 0 < r)
    (hDictionary : BulkDictionaryThrough A V K J) :
    ∀ j ≤ J+1, (((PhysicalT2BulkHistory.prescription A V).localCoefficients j).magnitude : ℝ) ≤
      2*(C*O.dBeta) := by
  have hLocal := (physicalT3_matched_prefix_of_seed_and_dictionary A V (J+1) O hCausal hV hSeed
    (fun j hj => (hDictionary.2.1 j (Nat.le_of_lt_succ hj)).1) hDictionary.1).1
  intro j hj
  rw [hLocal j hj]
  exact O.toProduction.sourceLocalMagnitude_le_of_uniformBounds hCausal hUniform hr j

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
