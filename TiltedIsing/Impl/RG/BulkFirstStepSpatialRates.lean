-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesSpatialReserve
public import TiltedIsing.Impl.RG.BulkFirstStepRates
public import TiltedIsing.Impl.RG.FirstSourcesCombinedCriterion
import Mathlib.Tactic

/-! # Quantitative canonical spatial input criterion

The rate in the proof of Theorem 5.13 [`thm:bulk-first-step`] is retained after the actual fat patch
transformation, external convolutions, and spatial reserve. This is an
input criterion, before the effective-kernel and constant-term estimates.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers TiltedIsing.Impl

/-- The canonical interaction inputs have an explicit stretched-exponential
rooted spatial budget, uniformly on one fixed source polydisc. The
external hypotheses are exactly the honeycomb-parity and free-liquid inputs. -/
theorem firstSourceCanonicalSpatialInteractionCriterion_rate_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D (3*(1+fatPatternGramConstant w)) u W B ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching, ∃ a G : ℝ, 0 < a ∧ 2*a ≤ b ∧ 2*a ≤ 1 ∧ 0 < G ∧
      (∀ x, (∑' y, firstTreeFastEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal G) ∧
      Summable (fun z => firstIntegrationSpatialWeight b z *
        ‖firstIntegrationExternalKernel D.weights ζ.toFun (2*d) 0 z‖) ∧
      ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      ∀ A : (HexVertex × HexVertex) → ℂ, (∀ e, ‖A e‖ ≤ 6*a) →
      ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
          (firstSourceCombinedSpatialActivity (fun p => Sum.inl p) L T D ζ.toFun d b a c
            (fun p => rgPlanarPatternSourceMultiplier p.1 A *
              firstTreeCanonicalInputCoefficient Q D.weights twist p) W B) S.val *
          rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure w/32)) S.val) ≤
            ENNReal.ofReal (C*Real.exp (-c₁*Real.rpow β (2/5))) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hdom⟩ := firstTreeCanonicalDomination_of_externalInputs
    hexistence hparity w F ζ c hc
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,a,K,G,ha,hab,ha₁,hK,hG,hs,hrow,hactual⟩ := hdom D hw hD hprofile
  refine ⟨W,B,hgram,L,T,a/2,G,by positivity,by linarith,by linarith,hG,?_,hs,?_⟩
  · intro x
    exact (ENNReal.tsum_le_tsum (fun y => firstTreeFastEndpointEdges_mono D (by linarith : 2*(a/2) ≤ 2*a) x y)).trans (hrow x)
  · have hP : 0 < freeDimerPressure w/2 := by
      have := (fatPatternPositivePressure w).2
      positivity
    obtain ⟨C,c₁,hC,hc₁,hrate⟩ := firstTreeInputSupportActivity_rate F K (freeDimerPressure w/2) hP
    refine ⟨C,c₁,hC,hc₁,?_⟩
    filter_upwards [hactual,hrate] with β hβactual hβsmall
    intro hβ ξ hξ Q twist htwist
    obtain ⟨hdet,ht,hf⟩ := hβactual hβ ξ hξ Q twist htwist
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
            (firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun d b a c W B) S.val *
              rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure w/32)) S.val := by
        apply ENNReal.tsum_le_tsum
        intro S
        apply mul_le_mul_of_nonneg_right _ bot_le
        exact firstSourceSupportActivity_mono _
          (firstSourceCanonical_spatialActivity_le Q L T D twist ζ.toFun d b (a/2) a c (6*(a/2)) hc (by linarith) W B A hA) _
      _ ≤ ∑' S : {S : Finset HexVertex // root ∈ S},
          firstTreeSupportActivity
            (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
            (firstTreeInputPatternActivity F β K ξ (freeDimerPressure w/2)) S.val *
              rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure w/32)) S.val := by
        simp_rw [firstTreeSupportActivity_bool
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun d b a c W B)]
        apply ENNReal.tsum_le_tsum
        intro S
        apply mul_le_mul_of_nonneg_right _ bot_le
        exact firstSourceSupportActivity_mono _ (fun P => add_le_add (ht P) (hf P)) _
      _ ≤ _ := by
        rw [firstSourceSupportActivity_image_rooted,firstTreeInputPatternActivity_pushforward]
        have he : (freeDimerPressure w/2)/16 = freeDimerPressure w/32 := by ring
        simpa only [he] using hβsmall hβ ξ hξ (firstTreePatchVertexEquiv.symm root)

end TiltedIsing.Impl.RG
