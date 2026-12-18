-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyCanonicalParameters
public import TiltedIsing.Impl.RG.FirstStepFamilyCanonicalThin
public import TiltedIsing.Impl.RG.FirstStepFamilyRows
public import TiltedIsing.Impl.RG.FirstTreesCanonicalSummation
import Mathlib.Tactic

/-! # Simultaneous canonical domination for the full cutoff class

See the proof of Proposition 5.12 [`prop:conditional-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. All constants, packing witnesses,
spatial reserves and temperature thresholds precede every member.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- All actual thin/fat canonical activities are dominated simultaneously.
The helper's explicit scale inequality is discharged for the moving class. -/
theorem firstStepFamilyCanonicalDomination_of_smallScale_and_externalInputs
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) :
    ∃ u a K : ℝ, 0 < u ∧ 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧ 0 < K ∧
    ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      (∀ x, (∑' y, firstStepFamilyEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal (8*C.rowMass)) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ member : ι,
      ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      FirstStepFamilyGramRepresentation D.covariance D.weights member (3*C.ordinaryMass) u W B →
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      (∀ P, firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B (P,false) ≤
        firstTreeThinPatternActivity F β K P) ∧
      (∀ P, firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B (P,true) ≤
        firstTreeFatPatternActivity F β ξ (freeDimerPressure D.weights/2) P) := by
  obtain ⟨u,hu,L,T,hfat⟩ := firstStepFamilyCanonicalParameters_of_smallScale_and_externalInputs
    hexistence hparity D F (2*Real.exp 1*c) (by positivity) hsmall
  have hP : 0 < freeDimerPressure D.weights := (fatPatternPositivePressure D.weights).2
  obtain ⟨a,ha,haedge,hares,_⟩ := firstTreeSpatialExponent_exists
    (min C.rowExponent (min C.externalExponent 1)) (freeDimerPressure D.weights/4)
      (lt_min C.rowExponent_pos (lt_min C.externalExponent_pos zero_lt_one)) (by positivity)
  have hae : 2*a ≤ C.rowExponent := haedge.trans (min_le_left _ _)
  have hab : 2*a ≤ C.externalExponent := haedge.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haone : 2*a ≤ 1 := haedge.trans ((min_le_right _ _).trans (min_le_right _ _))
  let K := firstStepFamilyThinConstant C (2*Real.exp 1*c) u
  have hK : 0 < K := by
    dsimp [K,firstStepFamilyThinConstant]
    have := C.externalMass_pos
    have := C.ordinaryMass_pos
    have := C.scale_pos
    positivity
  refine ⟨u,a,K*Real.exp (6*a),hu,ha,hab,haone,by positivity,L,T,
    firstStepFamilyEndpointEdges_row_le D (2*a) hae,?_⟩
  filter_upwards [hfat] with β hβfat
  intro hβ ξ hξ Q member W B hgram twist htwist
  have hfat' := hβfat hβ ξ hξ Q member W B hgram twist htwist
  refine ⟨?_,?_,?_⟩
  · rintro ⟨P,label⟩ hcoef
    cases label
    · rw [firstTreeCanonicalInputData_thin_matrix]; simp
    · have hactive : Q.planarFatPart P ≠ 0 := by
        intro he
        apply hcoef
        simp [firstTreeCanonicalInputCoefficient,he]
      exact (hfat' P hactive).1
  · intro P
    exact firstStepFamilyCanonicalThinActivity_le_of_envelope Q L T D member twist a c K W B P
      (firstStepFamilyCanonicalThinEnvelope D F L T (2*Real.exp 1*c) u (by positivity) hu member W B
        hgram β hβ ξ hξ Q twist htwist P)
  · intro P
    exact firstStepFamilyCanonicalFatActivity_le_of_envelope Q L T D member twist a c
      (freeDimerPressure D.weights) W B hares P (fun hactive => (hfat' P hactive).2)

end TiltedIsing.Impl.RG
