-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusEntropyLimit
public import TiltedIsing.Impl.RG.FirstNodeActual
public import TiltedIsing.Impl.RG.FirstNodeFatness
public import TiltedIsing.Impl.RG.FirstParametersProfile
public import TiltedIsing.Impl.RG.FirstParametersRadius
public import TiltedIsing.Impl.RG.FirstTreesCanonicalThin
public import TiltedIsing.Impl.RG.FirstTreesCanonicalFatActivity
import Mathlib.Tactic

/-! # Applying the thin/fat envelopes to the whole actual input family

See the proof of Proposition 5.12 [`prop:conditional-first-step`]. The bounds below use exactly the canonical matrices
and exactly one coefficient split. No replacement support or independently
chosen thin coefficient enters their application to the cumulant series.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge

/-- The fixed-cost thin estimate applies to the actual canonical identity
input, including its actual row and column coordinate enumerations. -/
theorem firstTreeCanonicalThinEnvelope_fixed_costs
    {Ξ : Type} [TopologicalSpace Ξ] (D : FirstIntegrationCutoff) (F : RGAdmissible Ξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (ζ : ℝ × ℝ → ℂ) (radius a c Cg u : ℝ) (hc : 0 ≤ c) (hCg : 0 < Cg) (hu : 0 < u)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, ∀ hβ : β ∈ F.betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
    ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
    ∀ (twist : Fin 3 → ℂ), (∀ r, ‖twist r‖ = 1) → ∀ P : RGPlanarPattern,
      firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T (P,false)).2.2
        D ζ radius a c (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) W B ≤
        (K*rgFermionThinRate F β)^(2*rgPlanarPatternSize P) := by
  obtain ⟨K,hK,h⟩ := firstTreePaddedThinEnvelope_fixed_costs D F ζ radius a c Cg u
    hc hCg hu W B hgram
  refine ⟨K,hK,?_⟩
  intro β hβ ξ hξ Q twist htwist P
  let S : SelectedPatchSupport (firstNodePattern P).black.card 0 :=
    selectedPatchIdentitySupport (firstNodePattern P).black (firstNodePattern P).white
      ((selectedPatchPattern_black_card _).trans (selectedPatchPattern_white_card _).symm)
  have hn : (firstNodePattern P).black.card = rgPlanarPatternSize P :=
    (selectedPatchPattern_black_card _).trans (firstNodePattern_card P)
  have hb : ∀ x y : Fin (firstNodePattern P).black.card → ℤ × ℤ,
      firstTreePaddedThinEnvelope D ζ radius a c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) x y W B ≤
        (K*rgFermionThinRate F β)^(2*(firstNodePattern P).black.card) := by
    rw [hn]
    exact h β hβ ξ hξ Q twist htwist P
  change firstTreePaddedPatchEnvelope S D ζ radius a c _ W B ≤ _
  rw [firstTreePaddedIdentityEnvelope_eq]
  simpa only [hn] using hb (fun i => selectedPatchFourierCoord (-S.black i))
    (fun i => selectedPatchFourierCoord (-S.white i))

/-- The active packed-support output of the parameter theorem is a
bound for the literal canonical fat input. This eliminates the existential
matrix witnesses before any all-order summation. -/
theorem firstTreeCanonicalFatEnvelope_of_packed_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius a c pressure : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (P : RGPlanarPattern)
    (hpacked : ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
      (⟨n,t,S⟩ : Σ n t, SelectedPatchSupport n t) =
        firstIntegrationCanonicalData L (firstNodePattern P) T ∧
      n = rgPlanarPatternSize P ∧
      firstTreePaddedPatchEnvelope S D ζ radius a c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B ≤
          Real.exp ((-pressure/4)*(2*n))) :
    firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T (P,true)).2.2
      D ζ radius a c (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B ≤
        Real.exp ((-pressure/2)*(rgPlanarPatternSize P : ℝ)) := by
  obtain ⟨n,t,S,heq,hn,hb⟩ := hpacked
  let E := fun data : Σ n t, SelectedPatchSupport n t =>
    firstTreePaddedPatchEnvelope data.2.2 D ζ radius a c
      (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B
  change E ⟨n,t,S⟩ ≤ _ at hb
  rw [heq,hn] at hb
  change E (firstIntegrationCanonicalData L (firstNodePattern P) T) ≤ _
  apply hb.trans_eq
  congr 1
  ring

end TiltedIsing.Impl.RG
