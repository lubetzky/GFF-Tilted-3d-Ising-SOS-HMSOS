-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalDomination
public import TiltedIsing.Impl.RG.FirstTreesMarkedConvergence
import Mathlib.Tactic

/-! # The rooted criterion is discharged for the actual canonical series

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Both original labels and all coefficient certificates
are retained. No rooted activity estimate is a premise of the theorem.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- Arbitrarily small rooted series for any fixed finite edge row norm,
after reflecting the actual planar supports. -/
theorem firstTreeAdmissiblePatternSeries_small_of_row
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (K pressure : ℝ) (hP : 0 < pressure)
    (k : HexVertex → HexVertex → ℝ≥0∞) (G : ℝ) (hG : 0 < G)
    (hrow : ∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
    ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ x : HexVertex,
      firstTreePatternSeries
        (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
        (firstTreeInputPatternActivity F β K ξ pressure) k x ≤ ENNReal.ofReal ε := by
  let k' := fun x y => k (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
  have hrow' (x : HexVertex) : (∑' y, k' x y) ≤ ENNReal.ofReal G := by
    exact (firstTreePatchVertexEquiv.tsum_eq (fun y => k (firstTreePatchVertexEquiv x) y)).le.trans
      (hrow (firstTreePatchVertexEquiv x))
  filter_upwards [firstTreeActualLabelledSupportSeries_small F K pressure hP k' G hG hrow' ε hε]
    with β hb
  intro hβ ξ hξ x
  rw [firstTreePatternSeries_image,firstTreePatternSeries_eq_supportSeries,
    firstTreeInputPatternActivity_pushforward]
  exact hb hβ ξ hξ _

/-- The whole actual thin/fat rooted criterion, with the correct order
of choices. The honeycomb-parity and free-liquid inputs are the only literature premises.
Every active determinant, coefficient, and occurrence cost is the actual
one, rather than a size envelope substituted into the cumulant. -/
theorem firstTreeCanonicalRooted_small_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d →
      FirstParametersUsesProfile D ζ →
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D (3*(1+fatPatternGramConstant w)) u W B ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : ℝ, 0 < a ∧ 2*a ≤ b ∧ 2*a ≤ 1 ∧
      Summable (fun z => firstIntegrationSpatialWeight b z*
        ‖firstIntegrationExternalKernel D.weights ζ.toFun (2*d) 0 z‖) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      ∀ x : HexVertex,
      firstTreePatternSeries
        (fun p : FirstTreeCanonicalInput =>
          (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        (firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun d b a c W B)
        (firstTreeFastEndpointEdges D (2*a)) x ≤ ENNReal.ofReal ε := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hdom⟩ := firstTreeCanonicalDomination_of_externalInputs
    hexistence hparity w F ζ c hc
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,a,K,G,ha,hab,ha₁,hK,hG,hs,hrow,hactual⟩ := hdom D hw hD hprofile
  refine ⟨W,B,hgram,L,T,a,ha,hab,ha₁,hs,?_⟩
  intro ε hε
  have hP : 0 < freeDimerPressure w/2 := by
    have := (fatPatternPositivePressure w).2; positivity
  filter_upwards [hactual, firstTreeAdmissiblePatternSeries_small_of_row
    F K (freeDimerPressure w/2) hP (firstTreeFastEndpointEdges D (2*a)) G hG hrow ε hε]
    with β hβactual hβseries
  intro hβ ξ hξ Q twist htwist
  obtain ⟨hdet,ht,hf⟩ := hβactual hβ ξ hξ Q twist htwist
  refine ⟨hdet,fun x => ?_⟩
  exact (firstTreeCanonicalPatternSeries_le _ F β K ξ (freeDimerPressure w/2)
    ht hf _ x).trans (hβseries hβ ξ hξ x)

end TiltedIsing.Impl.RG
