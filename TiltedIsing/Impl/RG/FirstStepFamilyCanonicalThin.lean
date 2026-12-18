-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyActivities
import Mathlib.Tactic

/-! # Explicit class-only canonical thin constant

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The constant is the existing numerical
class function, independent of the member and the chosen coefficient split.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge

/-- The canonical identity input obeys the class-only thin bound. -/
theorem firstStepFamilyCanonicalThinEnvelope
    {ι : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (c u : ℝ) (hc : 0 ≤ c) (hu : 0 < u) (member : ι)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member (3*C.ordinaryMass) u W B)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1) (P : RGPlanarPattern) :
    firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T (P,false)).2.2 c
      (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) W B ≤
      (firstStepFamilyThinConstant C c u*rgFermionThinRate F β)^(2*rgPlanarPatternSize P) := by
  let S : SelectedPatchSupport (firstNodePattern P).black.card 0 :=
    selectedPatchIdentitySupport (firstNodePattern P).black (firstNodePattern P).white
      ((selectedPatchPattern_black_card _).trans (selectedPatchPattern_white_card _).symm)
  have hn : (firstNodePattern P).black.card = rgPlanarPatternSize P :=
    (selectedPatchPattern_black_card _).trans (firstNodePattern_card P)
  have hb : ∀ x y : Fin (firstNodePattern P).black.card → ℤ × ℤ,
      firstStepFamilyPaddedThinEnvelope D member c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) x y W B ≤
        (firstStepFamilyThinConstant C c u*rgFermionThinRate F β)^(2*(firstNodePattern P).black.card) := by
    rw [hn]
    exact firstStepFamilyPaddedThinEnvelope_of_admissible D F c hc u hu member W B hgram
      β hβ ξ hξ Q twist htwist P
  change firstStepFamilyPaddedPatchEnvelope D member S c _ W B ≤ _
  rw [firstStepFamilyPaddedIdentityEnvelope_eq]
  simpa only [hn] using hb (fun i => selectedPatchFourierCoord (-S.black i))
    (fun i => selectedPatchFourierCoord (-S.white i))

end TiltedIsing.Impl.RG
