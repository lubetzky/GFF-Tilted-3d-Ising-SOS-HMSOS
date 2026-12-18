-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalRooted
public import TiltedIsing.Impl.RG.FirstTreesCanonicalSmallRadius
import Mathlib.Tactic

/-! # Eventual domination of the entire actual canonical family

See the proof of Proposition 5.12 [`prop:conditional-first-step`]. The cutoff, Gram vectors, patch construction and
external profile are fixed before temperature and input patterns.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Ordered parameters and actual node envelopes, simultaneously for
every common split certificate and every thin/fat input. The edge row
norm is finite, fixed, and is not required to be small. -/
theorem firstTreeCanonicalDomination_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d nodeExponent : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < nodeExponent ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d →
      FirstParametersUsesProfile D ζ →
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D (3*(1+fatPatternGramConstant w)) u W B ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a K G : ℝ, 0 < a ∧ 2*a ≤ nodeExponent ∧ 2*a ≤ 1 ∧ 0 < K ∧ 0 < G ∧
      Summable (fun z => firstIntegrationSpatialWeight nodeExponent z*
        ‖firstIntegrationExternalKernel D.weights ζ.toFun (2*d) 0 z‖) ∧
      (∀ x, (∑' y, firstTreeFastEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal G) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      (∀ P, firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun d nodeExponent a c W B
          (P,false) ≤ firstTreeThinPatternActivity F β K P) ∧
      (∀ P, firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun d nodeExponent a c W B
          (P,true) ≤ firstTreeFatPatternActivity F β ξ (freeDimerPressure w/2) P) := by
  obtain ⟨u,d,η,b,hu,hd,hd₁,hdangle,hboundary,hexternal,hη,hb,hb₁,hs,_,hparams⟩ :=
    firstTreeCanonicalFatParameters_smallRadius_of_externalInputs
      hexistence hparity w F ζ (2*Real.exp 1*c) (by positivity)
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,hfat⟩ := hparams D hw hD hprofile
  obtain ⟨e,G,he,hG,hrow⟩ := firstTreeFastWeightedEdges_finite D (by simpa [hw,hD] using hboundary)
  have hP : 0 < freeDimerPressure w := (fatPatternPositivePressure w).2
  obtain ⟨a,ha,haedge,hares,ha₁⟩ := firstTreeSpatialExponent_exists
    (min e (min b 1)) (freeDimerPressure w/4)
      (lt_min he (lt_min hb zero_lt_one)) (by positivity)
  have hae : 2*a ≤ e := haedge.trans (min_le_left _ _)
  have hab : 2*a ≤ b := haedge.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haone : 2*a ≤ 1 := haedge.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCg : 0 < 3*(1+fatPatternGramConstant w) := by
    linarith [fatPatternGramConstant_nonneg w]
  obtain ⟨K,hK,hthin⟩ := firstTreeCanonicalThinEnvelope_fixed_costs D F L T
    ζ.toFun d b (2*Real.exp 1*c) (3*(1+fatPatternGramConstant w)) u
    (by positivity) hCg hu W B hgram
  refine ⟨W,B,hgram,L,T,a,K*Real.exp (6*a),4*G,ha,hab,haone,
    by positivity,by positivity,?_,?_,?_⟩
  · simpa only [hw] using hs
  · intro x
    apply (ENNReal.tsum_le_tsum (fun y => firstTreeFastEndpointEdges_mono D hae x y)).trans
    exact firstTreeFastEndpointEdges_row_le D e G hG.le hrow x
  filter_upwards [hfat] with β hβfat
  intro hβ ξ hξ Q twist htwist
  refine ⟨?_,?_,?_⟩
  · rintro ⟨P,label⟩ hcoef
    cases label
    · rw [firstTreeCanonicalInputData_thin_matrix]
      simp
    · have hactive : Q.planarFatPart P ≠ 0 := by
        intro he
        apply hcoef
        simp [firstTreeCanonicalInputCoefficient,he]
      obtain ⟨n,t,S,heq,hn,hdet,_⟩ := hβfat hβ ξ hξ Q twist htwist P hactive
      let det := fun data : Σ n t, SelectedPatchSupport n t =>
        (selectedPatchMatrix data.2.2 D.weights).det
      change det ⟨n,t,S⟩ ≠ 0 at hdet
      rw [heq] at hdet
      exact hdet
  · intro P
    exact firstTreeCanonicalThinActivity_le_of_envelope Q L T D twist ζ.toFun d b a c K W B P
      (hthin β hβ ξ hξ Q twist htwist P)
  · intro P
    apply firstTreeCanonicalFatActivity_le_of_envelope Q L T D twist ζ.toFun d b a c
      (freeDimerPressure w) W B hares P
    intro hactive
    exact firstTreeCanonicalFatEnvelope_of_packed_bound Q L T D twist ζ.toFun d b
      (2*Real.exp 1*c) (freeDimerPressure w) W B P
      (by
        obtain ⟨n,t,S,heq,hn,_,he⟩ := hβfat hβ ξ hξ Q twist htwist P hactive
        exact ⟨n,t,S,heq,hn,he⟩)

end TiltedIsing.Impl.RG
