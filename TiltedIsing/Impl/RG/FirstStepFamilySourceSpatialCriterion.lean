-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyDomination
public import TiltedIsing.Impl.RG.FirstStepFamilyMixed
public import TiltedIsing.Impl.RG.FirstSourcesCanonicalCriterion
import Mathlib.Tactic

/-! # Uniform edge-source criterion for the actual cutoff family

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. A positive source radius is chosen
before temperature, all family members and all source locations.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers TiltedIsing.Impl
variable {ι : Type*} {C : FirstStepFamilyConstants}

theorem firstStepFamilyEndpointEdges_mono (D : FirstStepFamilyData ι C)
    {a b : ℝ} (hab : a ≤ b) (x y : HexVertex) :
    firstStepFamilyEndpointEdges D a x y ≤ firstStepFamilyEndpointEdges D b x y := by
  have h (x y : HexVertex) :
      ENNReal.ofReal (firstIntegrationTreeSpatialWeight a (y.1-x.1)*D.envelope (y.1-x.1)) ≤
      ENNReal.ofReal (firstIntegrationTreeSpatialWeight b (y.1-x.1)*D.envelope (y.1-x.1)) := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (D.envelope_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_left (add_le_add (h x y) (h y x)) bot_le

/-- The actual interaction-source activities pay a strict spatial reserve,
uniformly in the member, source field and source positions. -/
theorem firstStepFamilySourceSpatialInteractionCriterion_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) :
    ∃ u a : ℝ, 0 < u ∧ 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧
    ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      (∀ x, (∑' y, firstStepFamilyEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal (8*C.rowMass)) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
    ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
    ∀ member : ι,
    ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation D.covariance D.weights member (3*C.ordinaryMass) u W B →
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
    ∀ A : (HexVertex × HexVertex) → ℂ, (∀ e, ‖A e‖ ≤ 6*a) →
    ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
          (firstStepFamilySourceCombinedSpatialActivity (fun p => Sum.inl p) L T D member a c
            (fun p => rgPlanarPatternSourceMultiplier p.1 A *
              firstTreeCanonicalInputCoefficient Q D.weights twist p) W B) S.val *
          rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure D.weights/32)) S.val) ≤
            ENNReal.ofReal δ := by
  obtain ⟨u,a,K,hu,ha,hab,haone,hK,L,T,hrow,hdom⟩ :=
    firstStepFamilyCanonicalDomination_of_smallScale_and_externalInputs hexistence hparity D F c hc hsmall
  refine ⟨u,a/2,hu,by positivity,by linarith,by linarith,L,T,?_,?_⟩
  · intro x
    exact (ENNReal.tsum_le_tsum (fun y => firstStepFamilyEndpointEdges_mono D
      (by linarith : 2*(a/2) ≤ 2*a) x y)).trans (hrow x)
  intro δ hδ
  have hP : 0 < freeDimerPressure D.weights/2 := by
    have := (fatPatternPositivePressure D.weights).2
    positivity
  filter_upwards [hdom,firstTreeInputSupportActivity_small F K (freeDimerPressure D.weights/2)
    hP δ hδ] with β hactual hsmall
  intro hβ ξ hξ Q member W B hgram twist htwist
  obtain ⟨hdet,ht,hf⟩ := hactual hβ ξ hξ Q member W B hgram twist htwist
  refine ⟨hdet,?_⟩
  intro A hA root
  have hsupport (p : FirstTreeCanonicalInput) :
      firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2 =
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv :=
    firstTreeCanonicalInputData_support L T p
  simp_rw [hsupport]
  calc
    _ ≤ ∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p : FirstTreeCanonicalInput => (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
          (firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B) S.val *
            rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure D.weights/32)) S.val := by
      apply ENNReal.tsum_le_tsum
      intro S
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact firstSourceSupportActivity_mono _
        (firstStepFamilySourceCanonical_spatialActivity_le Q L T D member twist (a/2) a c (6*(a/2)) hc (by linarith) W B A hA) _
    _ ≤ ∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity F β K ξ (freeDimerPressure D.weights/2)) S.val *
            rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure D.weights/32)) S.val := by
      simp_rw [firstTreeSupportActivity_bool
        (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
        (firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B)]
      apply ENNReal.tsum_le_tsum
      intro S
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact firstSourceSupportActivity_mono _ (fun P => add_le_add (ht P) (hf P)) _
    _ ≤ _ := by
      rw [firstSourceSupportActivity_image_rooted,firstTreeInputPatternActivity_pushforward]
      have he : (freeDimerPressure D.weights/2)/16 = freeDimerPressure D.weights/32 := by ring
      simpa only [he] using hsmall hβ ξ hξ (firstTreePatchVertexEquiv.symm root)

end TiltedIsing.Impl.RG
