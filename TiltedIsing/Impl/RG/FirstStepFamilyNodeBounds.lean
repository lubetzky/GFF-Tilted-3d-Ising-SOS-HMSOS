-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyDomination
import Mathlib.Tactic

/-! # Uniform canonical fat and thin node estimates

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The original determinant, strictly negative fat
exponent and small thin activity are retained on the literal canonical
input carrier. All witnesses precede every class member.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- One canonical construction and numerical constants control both labels.
The fat activity is the actual admissible activity with exponent `-P/4`
per dimer; the thin activity has the rate `rgFermionThinRate F β → 0`.
The edge row bound is the fixed class mass, not a member-dependent choice.
See the proof of Proposition 5.12 [`prop:conditional-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. -/
def FirstStepFamilyUniformNodeBounds {Ξ : Type} [TopologicalSpace Ξ]
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ) : Prop :=
  ∃ u a K : ℝ, 0 < u ∧ 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧ 0 < K ∧
  ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
    (∀ x, (∑' y, firstStepFamilyEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal (8*C.rowMass)) ∧
  ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
  ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ, ∀ member : ι,
  ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation D.covariance D.weights member (3*C.ordinaryMass) u W B ∧
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      (∀ P, firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B (P,false) ≤
        firstTreeThinPatternActivity F β K P) ∧
      (∀ P, firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B (P,true) ≤
        firstTreeFatPatternActivity F β ξ (freeDimerPressure D.weights/2) P)

/-- Discharge all node estimates for a numerical class at a small scale. -/
theorem firstStepFamilyUniformNodeBounds_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) : FirstStepFamilyUniformNodeBounds D F c := by
  obtain ⟨u,a,K,hu,ha,hab,haone,hK,L,T,hrow,hdom⟩ :=
    firstStepFamilyCanonicalDomination_of_smallScale_and_externalInputs hexistence hparity D F c hc hsmall
  refine ⟨u,a,K,hu,ha,hab,haone,hK,L,T,hrow,?_⟩
  filter_upwards [hdom] with β hβdom
  intro hβ ξ hξ Q member
  obtain ⟨W,B,hgram,_⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu member
  exact ⟨W,B,hgram,hβdom hβ ξ hξ Q member W B hgram⟩

end TiltedIsing.Impl.RG
