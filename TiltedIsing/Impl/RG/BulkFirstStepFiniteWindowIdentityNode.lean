-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalWindowMatching
public import TiltedIsing.Impl.RG.BulkFirstStepExponentialNode
import Mathlib.Tactic

/-! # Recovery of the exact finite-window generating function

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. All radius conditions below are discharged on the very
radius chosen for the source bounds. Sources are independent of Ω .
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers MeasureTheory
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Integrating the remaining field recovers the original matching observable,
and the original whole Gaussian keeps the vertex gauge identity (the proof of Theorem 5.13 [`thm:bulk-first-step`]).
Finite graph coordinates represent the actual physical endpoints. -/
def FirstBulkMatchingRecoveryAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile) : Prop :=
    ∀ (μ : Measure Dimers.PlaneHoneycombMatching),
    IsProbabilityMeasure μ → IsFreeTorusLocalLimit D.weights μ →
    ∀ (window : Finset HexVertex),
    ∀ {m : ℕ} (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord),
    ∀ (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2))),
    ∀ (hP : ∀ p ∈ firstBulkInteractionPatterns window, FirstBulkGraphContainsPattern G b u p),
    ∀ (coords : FirstBulkInteractionGraphCoordinates L T window G b u) (a : WindowEdge G → ℂ),
    let J := firstBulkGraphSourceSet G b u
    let coefficient := firstSourceCombinedCoefficient Q D.weights (fun _ => 1)
      (firstBulkGraphSource G b u a ∘ firstNodeOrientEdge) J (firstBulkGraphFreeSourceValues G b u a) ∘
        firstSourceFiniteInputMap J
    Filter.Tendsto (fun U : Finset (ℤ × ℤ) =>
      gaussianCovarianceFunctional
        (Matrix.of (fun i j => firstIntegrationSlowKernel D
          (firstBulkSlowOutputSites U j-firstBulkSlowOutputSites U i)))
        (firstSourceInteractionWindowGaussianExponential L T D ζ.toFun D.d.1 1
          (firstBulkSlowOutputSites U) J coefficient window)) Filter.atTop
      (nhds (∫ M, windowPatternSourceObservable G
        (firstBulkCanonicalGraphCoefficients F β ξ (firstBulkInteractionPatterns window) G b u hP)
        a (planeWindowRecord G b u M) ∂μ)) ∧
    (∀ (v : Fin m ⊕ Fin m) (hv : FirstBulkWindowFullStar G b u v) (t : ℂ),
      let Z := fun a => gaussianCovarianceFunctional (planePatternFreeKernel D.weights b u)⁻¹
        (NormedSpace.exp (firstBulkOriginalPhysicalAction F β ξ D.weights (fun _ => 1)
          (firstBulkGraphSource G b u a ∘ firstNodeOrientEdge)
          (firstBulkInteractionPatterns window) (firstBulkGraphSourceSet G b u)
          (firstBulkGraphFreeSourceValues G b u a) (firstBulkGraphField b u)))
      Z (firstBulkWindowGaugeShift G a v t) = Complex.exp t * Z a)

set_option backward.isDefEq.respectTransparency false in
/-- The exposed same-radius bounds discharge the chart requirements. -/
theorem firstBulkMatchingRecoveryAt_of_radius
    (hbulk : WeightedBulkLocalStatisticsInput)
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile) (hd : D.d.1 ≤ 1/2)
    (hangle : D.d.1 ≤ liquidRootAngle₁ D.weights/4)
    (hmargin : 4*D.d.1 + max ‖liquidRootPlus D.weights‖ ‖liquidRootMinus D.weights‖ < Real.pi) :
    FirstBulkMatchingRecoveryAt Q L T D ζ := by
  have hθ := (liquidRootAngles_mem_Ioo D.weights).1.1
  have hx : |(liquidRootPlus D.weights-liquidRootMinus D.weights).1| ≤
      ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖ := by
    rw [Prod.norm_def]
    exact (Real.norm_eq_abs _ ▸ le_max_left _ _)
  have he : (liquidRootPlus D.weights-liquidRootMinus D.weights).1 =
      2*liquidRootAngle₁ D.weights := by
    simp [liquidRootPlus,liquidRootMinus]; ring
  rw [he,abs_of_pos (by positivity)] at hx
  have hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖ := by linarith
  intro μ hμ hlim window m G b u hadj hP coords a
  refine ⟨firstBulkInteractionWindowGaussian_matching_tendsto_of_smallRadius
    hbulk D ζ (by linarith) hsep hmargin μ hμ hlim Q L T window G b u hadj hP coords a,?_⟩
  intro v hv t
  exact firstBulkCanonicalPhysicalGaussian_gauge_of_weightedBulkLocalStatistics
    hbulk D.weights μ hμ hlim F β ξ (firstBulkInteractionPatterns window) G b u hadj hP v hv a t

theorem bulkFirstStepFiniteWindowIdentityNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R →
        FirstSourcesAt Q L T D ζ.toFun d c a ρ
          (ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+ρ))) twist ∧
        FirstBulkFastIdentityAt Q L T D ζ.toFun d 1 ρ twist ∧
        FirstBulkMatchingRecoveryAt Q L T D ζ := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,hnode⟩ :=
    bulkFirstStepExponentialNode_of_externalInputs hexistence hparity w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,hbounds⟩ := hnode D hw hD hprofile
  refine ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ ξ hξ Q twist htwist ρ hρ hρR
  obtain ⟨hs,hi⟩ := hβbounds hβ ξ hξ Q twist htwist ρ hρ hρR
  exact ⟨hs,hi,firstBulkMatchingRecoveryAt_of_radius hbulk Q L T D ζ
    (by simpa [hD] using hd₁) (by simpa [hw,hD] using hdangle)
    (by simpa [hw,hD] using hmargin)⟩

theorem bulkFirstStepFiniteWindowIdentityNode_nonvacuous_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∃ D : FirstIntegrationCutoff, D.weights = w ∧ D.d.1 = d ∧
      FirstParametersUsesProfile D firstParametersProfile ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R →
        FirstSourcesAt Q L T D firstParametersProfile.toFun d c a ρ
          (ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+ρ))) twist ∧
        FirstBulkFastIdentityAt Q L T D firstParametersProfile.toFun d 1 ρ twist ∧
        FirstBulkMatchingRecoveryAt Q L T D firstParametersProfile := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,hnode⟩ :=
    bulkFirstStepFiniteWindowIdentityNode_of_externalInputs hexistence hparity hbulk w F firstParametersProfile c
  exact ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,firstParametersCutoff w d hd hdangle,rfl,rfl,
    firstParametersCutoff_usesProfile w d hd hdangle,
    hnode (firstParametersCutoff w d hd hdangle) rfl rfl
      (firstParametersCutoff_usesProfile w d hd hdangle)⟩

end TiltedIsing.Impl.RG

/-!
## Statement — `thm:bulk-first-step#finite-window-identity`

Verbatim Lean statement:

```lean
theorem bulkFirstStepFiniteWindowIdentityNode_of_externalInputs
 {Ξ : Type} [TopologicalSpace Ξ]
 (hexistence: FreeLiquidLawExistenceInput) (hparity: HoneycombTorusParitySignInput)
 (hbulk: WeightedBulkLocalStatisticsInput)
 (w: LiquidHoneycombWeights) (F: RGAdmissible Ξ)
 (ζ : FirstParametersProfile) (c: {x: ℝ // 0 < x}):
 ∃ u d b: ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
 ∀ D: FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
 ∃ L: ℕ+, ∃ T: Dimers.PlaneHoneycombMatching,
 ∃ a: {x: ℝ // 0 < x}, ∃ R C c₁ : ℝ,
 0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
 ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
 ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
 ∀ Q: RGCoefficientSplitCertificate F β hβ ξ hξ,
 ∀ twist: Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
 ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R →
 FirstSourcesAt Q L T D ζ.toFun d c a ρ
 (ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+ρ))) twist ∧
 FirstBulkFastIdentityAt Q L T D ζ.toFun d 1 ρ twist ∧
 FirstBulkMatchingRecoveryAt Q L T D ζ
```

* conditional hypotheses: `hexistence`, `hparity`, `hbulk` are the free-liquid law-existence, honeycomb-parity and weighted-bulk inputs, respectively. No other proof ingredient is a hypothesis.
* Fixed source data (Theorem 5.13 [`thm:bulk-first-step`]): `w` is the liquid slope, `F` the entire admissible family, `c` the positive finite field-degree weight. `ζ` specifies the external profile. The nonvacuous helper instantiates the compiled profile and cutoff.
* Ordered smallness (Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]): `∃ u d b` precedes every temperature, window and source set. The retained external margin is a conclusion at that same `d`, not a hypothesis or a second radius choice.
* Cutoff and canonical family: `∀ D`, the two equalities and `FirstParametersUsesProfile` specify the source cutoff at that radius; `∃ L,T` choose the canonical patch construction.
* Constants (Theorem 5.13 [`thm:bulk-first-step`]): `∃ a,R,C,c₁` precedes `∀ᶠ β`, all auxiliary parameters, windows and source sets. Their positivity is explicit; `R` is the common source radius.
* Temperature and family quantifiers: `∀ᶠ β in atTop`, then `hβ`, `ξ,hξ,Q` and unit `twist`. `Q` is any coefficient split certificate, not an assumed estimate or matching identification.
* First integration (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]): `FirstSourcesAt` includes absolute convergence and analyticity of the actual coefficients. `FirstBulkFastIdentityAt` states the exponential identity, zero constant coefficient of the remaining potential, and the scalar's connected-series branch, with physical field-degree weight 1.
* Exact generating function (the proof of Theorem 5.13 [`thm:bulk-first-step`]): `FirstBulkMatchingRecoveryAt` integrates the actual remaining-field Gaussian by finite site exhaustion and identifies its limit with the original finite matching observable. It also states the vertex gauge factor `Complex.exp t` of the original whole Gaussian at both vertex colors.
* Finite representation: the graph, embeddings, adjacency, pattern coverage and occurrence coordinates inside `FirstBulkMatchingRecoveryAt` specify the physical finite matching observable. They are universally quantified finite representations; no matching law identification, source-containment or inverse-minor hypothesis is inserted.
* Independent sources: interaction `window` and graph source set are separate. No `F ⊆ Ω` premise occurs.
-/
