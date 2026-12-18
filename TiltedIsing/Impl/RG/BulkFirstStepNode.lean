-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepJointBounds
public import TiltedIsing.Impl.RG.BulkFirstStepFiniteWindowIdentityNode
public import TiltedIsing.Impl.RG.BulkFirstStepWindowLimitNode
public import TiltedIsing.Impl.RG.BulkFirstStepMarkedWindowKernel
import Mathlib.Tactic

/-! # First integration for bulk coefficient families

Theorem 5.13 [`thm:bulk-first-step`]. The source estimates, marked coefficients, finite-window
identity and exact matching/gauge recovery share one choice of parameters.
The result is conditional on the honeycomb-parity, weighted-bulk and free-liquid inputs.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology ENNReal NNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers MeasureTheory
open scoped FirstSourceGaussianBanach

/-- Source-location Taylor norm, including scalar terms with nonzero
multi-index and the ordinary Taylor factorial convention (Theorem 5.13 [`thm:bulk-first-step`]). -/
def FirstBulkMarkedNormAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d : ℝ) (c a : {x : ℝ // 0 < x}) (ρ : ℝ≥0)
    (C : ℝ≥0∞) (twist : Fin 3 → ℂ) : Prop :=
  ∀ (J : Finset FirstSourceEdge) (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex),
    firstBulkSourceMarkedNorm
      (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
        (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
        L T D ζ d sites window) a c ρ ≤ C

/-- Bound on the actual constant of the connected logarithm (Theorem 5.13 [`thm:bulk-first-step`]).
The source set is free, independently of the interaction window. -/
def FirstBulkScalarBoundAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d c ρ δ K : ℝ) (twist : Fin 3 → ℂ) : Prop :=
  ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
    (∀ e, ‖A e‖ ≤ ρ) → (∀ e ∈ J, ‖Afree e‖ ≤ ρ) →
    ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site →
    ∀ window : Finset HexVertex,
    ENNReal.ofReal ‖firstBulkWindowConstant L T D ζ d c site J
      (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) window‖ ≤
      (window.card : ℝ≥0∞)*ENNReal.ofReal δ + (J.card : ℝ≥0∞)*ENNReal.ofReal (K*ρ)

/-- `thm:bulk-first-step`: one parameter choice gives all bounds, analytic
continuation, fixed-root window limits, source marks, and exact gauge recovery. -/
theorem bulkFirstStepNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      let δ := C*Real.exp (-c₁*Real.rpow β (2/5))
      FirstBulkSourceWindowNormAt Q L T D ζ.toFun d c a 0 (ENNReal.ofReal δ) twist ∧
      FirstBulkScalarBoundAt Q L T D ζ.toFun d c.val 0 δ C twist ∧
      FirstBulkZeroSourceTranslationAt Q L T D twist ζ.toFun d ∧
      FirstBulkMatchingRecoveryAt Q L T D ζ ∧
      ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
        FirstSourcesAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
        FirstBulkSourceWindowNormAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
        FirstBulkScalarBoundAt Q L T D ζ.toFun d c.val ρ δ C twist ∧
        FirstBulkFastIdentityAt Q L T D ζ.toFun d 1 ρ twist ∧
        FirstBulkWindowConvergenceAt Q L T D ζ.toFun d c a ρ twist ∧
        FirstBulkMarkedNormAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,hnode⟩ :=
    firstBulkJointBounds_of_externalInputs hexistence hparity w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,R,K,C₀,c₁,hR,hR₁,hK,hC₀,hc₁,hbounds⟩ := hnode D hw hD hprofile
  let C := 1+C₀+K
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith
  have hCC : C₀ ≤ C := by dsimp [C]; linarith
  have hKC : K ≤ C := by dsimp [C]; linarith
  refine ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ ξ hξ Q twist htwist
  dsimp only
  let e := Real.exp (-c₁*Real.rpow β (2/5))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hδ : C₀*e ≤ C*e := mul_le_mul_of_nonneg_right hCC he
  obtain ⟨hs₀,hcard₀,_⟩ := hβbounds hβ ξ hξ Q twist htwist 0 le_rfl hR.le
  have hz : FirstSourcesAt Q L T D ζ.toFun d c a 0 (ENNReal.ofReal (C*e)) twist := by
    apply firstSourcesAt_mono_bound Q L T D ζ.toFun d c a 0 _ _ twist _ hs₀
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_zero,add_zero] using hδ
  have hc₀ := firstBulkSourceCardinalityAt_mono_budget Q L T D ζ.toFun d c.val 0 _ _ _ _
    twist le_rfl hδ hKC hcard₀
  have hscalar₀ : FirstBulkScalarBoundAt Q L T D ζ.toFun d c.val 0 (C*e) C twist := by
    intro J A Afree hA hfree dout site hinj window
    exact firstBulkWindowConstant_sourceCardinality_bound Q L T D ζ.toFun d c a 0 (C*e) C
      twist _ hz hc₀ J A Afree hA hfree site hinj window
  refine ⟨firstBulkSourceWindowNormAt_of_firstSourcesAt Q L T D ζ.toFun d c a 0 _ twist hz,
    hscalar₀,firstBulkZeroSourceTranslationAt Q L T D twist ζ.toFun d,
    firstBulkMatchingRecoveryAt_of_radius hbulk Q L T D ζ
      (by simpa [hD] using hd₁) (by simpa [hw,hD] using hdangle)
      (by simpa [hw,hD] using hmargin),?_⟩
  intro ρ hρR
  obtain ⟨hs,hcard,hmark⟩ := hβbounds hβ ξ hξ Q twist htwist ρ ρ.property hρR
  have hbudget : C₀*e+K*(ρ : ℝ) ≤ C*(C*e+(ρ : ℝ)) := by
    have hδ' : C₀*e ≤ C*(C*e) := hδ.trans (by nlinarith [mul_nonneg hC.le he])
    nlinarith [mul_le_mul_of_nonneg_right hKC ρ.property]
  have hS := firstSourcesAt_mono_bound Q L T D ζ.toFun d c a ρ _ _ twist
    (ENNReal.ofReal_le_ofReal hbudget) hs
  have hc' := firstBulkSourceCardinalityAt_mono_budget Q L T D ζ.toFun d c.val ρ _ _ _ _
    twist ρ.property hδ hKC hcard
  refine ⟨hS,firstBulkSourceWindowNormAt_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _ twist hS,
    ?_,firstBulkFastIdentityAt_unscaled_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _ twist hS,
    firstBulkWindowConvergenceAt_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _
      ENNReal.ofReal_ne_top twist hS,?_⟩
  · intro J A Afree hA hfree dout site hinj window
    exact firstBulkWindowConstant_sourceCardinality_bound Q L T D ζ.toFun d c a ρ (C*e) C
      twist _ hS hc' J A Afree hA hfree site hinj window
  · intro J sites window
    apply le_trans _ (ENNReal.ofReal_le_ofReal hbudget)
    apply firstBulkWindowTaylorKernel_bound_of_marked _ _ L T D ζ.toFun d sites window a c ρ
    intro n root
    have heout : (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n := by
      funext j
      exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    have hout : Function.Injective (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) := by
      rw [heout]
      exact firstTreeWindowOutput_injective sites n
    have hh := hmark J n (firstTreeWindowSite sites n) (sites.injective.comp Fin.val_injective)
      (fun j => (firstTreeWindowOutput sites n j).1) hout root
    simpa only [heout] using hh

theorem bulkFirstStepNode_nonvacuous_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∃ D : FirstIntegrationCutoff, D.weights = w ∧ D.d.1 = d ∧
      FirstParametersUsesProfile D firstParametersProfile ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      let δ := C*Real.exp (-c₁*Real.rpow β (2/5))
      FirstBulkSourceWindowNormAt Q L T D firstParametersProfile.toFun d c a 0 (ENNReal.ofReal δ) twist ∧
      FirstBulkScalarBoundAt Q L T D firstParametersProfile.toFun d c.val 0 δ C twist ∧
      FirstBulkZeroSourceTranslationAt Q L T D twist firstParametersProfile.toFun d ∧
      FirstBulkMatchingRecoveryAt Q L T D firstParametersProfile ∧
      ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
        FirstSourcesAt Q L T D firstParametersProfile.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
        FirstBulkSourceWindowNormAt Q L T D firstParametersProfile.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
        FirstBulkScalarBoundAt Q L T D firstParametersProfile.toFun d c.val ρ δ C twist ∧
        FirstBulkFastIdentityAt Q L T D firstParametersProfile.toFun d 1 ρ twist ∧
        FirstBulkWindowConvergenceAt Q L T D firstParametersProfile.toFun d c a ρ twist ∧
        FirstBulkMarkedNormAt Q L T D firstParametersProfile.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,hnode⟩ :=
    bulkFirstStepNode_of_externalInputs hexistence hparity hbulk w F firstParametersProfile c
  exact ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,firstParametersCutoff w d hd hdangle,rfl,rfl,
    firstParametersCutoff_usesProfile w d hd hdangle,
    hnode (firstParametersCutoff w d hd hdangle) rfl rfl
      (firstParametersCutoff_usesProfile w d hd hdangle)⟩

end TiltedIsing.Impl.RG

/-!
## Statement — `thm:bulk-first-step`

Verbatim Lean statement:

```lean
theorem bulkFirstStepNode_of_externalInputs
 {Ξ : Type} [TopologicalSpace Ξ]
 (hexistence: FreeLiquidLawExistenceInput) (hparity: HoneycombTorusParitySignInput)
 (hbulk: WeightedBulkLocalStatisticsInput)
 (w: LiquidHoneycombWeights) (F: RGAdmissible Ξ)
 (ζ : FirstParametersProfile) (c: {x: ℝ // 0 < x}):
 ∃ u d b: ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
 ∀ D: FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
 ∃ L: ℕ+, ∃ T: Dimers.PlaneHoneycombMatching,
 ∃ a: {x: ℝ // 0 < x}, ∃ R C c₁ : ℝ,
 0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
 ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
 ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
 ∀ Q: RGCoefficientSplitCertificate F β hβ ξ hξ,
 ∀ twist: Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
 let δ := C*Real.exp (-c₁*Real.rpow β (2/5))
 FirstBulkSourceWindowNormAt Q L T D ζ.toFun d c a 0 (ENNReal.ofReal δ) twist ∧
 FirstBulkScalarBoundAt Q L T D ζ.toFun d c.val 0 δ C twist ∧
 FirstBulkZeroSourceTranslationAt Q L T D twist ζ.toFun d ∧
 FirstBulkMatchingRecoveryAt Q L T D ζ ∧
 ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
 FirstSourcesAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
 FirstBulkSourceWindowNormAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
 FirstBulkScalarBoundAt Q L T D ζ.toFun d c.val ρ δ C twist ∧
 FirstBulkFastIdentityAt Q L T D ζ.toFun d 1 ρ twist ∧
 FirstBulkWindowConvergenceAt Q L T D ζ.toFun d c a ρ twist ∧
 FirstBulkMarkedNormAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist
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
* Zero source (Theorem 5.13 [`thm:bulk-first-step`]): `δ := C*Real.exp (-c₁*Real.rpow β (2/5))`; `FirstBulkSourceWindowNormAt ... 0 δ` is the anchored supremum bound and `FirstBulkScalarBoundAt ... 0 δ C` is the actual scalar bound `δ*|Ω|` (the source term vanishes).
* Source bounds (Theorem 5.13 [`thm:bulk-first-step`]): `∀ ρ : ℝ≥0, ρ ≤ R` gives `C*(δ+ρ)` for the anchored norm and `δ*|Ω|+C*ρ*|F|` for the scalar, which is stronger than the printed source scalar bound.
* Analyticity (Theorem 5.13 [`thm:bulk-first-step`]): `FirstSourcesAt` contains `AnalyticOnNhd` on the open source ball, for arbitrary complex normed source spaces and norm-one edge evaluations, and termwise derivative convergence on smaller balls.
* Window limit (Theorem 5.13 [`thm:bulk-first-step`]): `FirstBulkWindowConvergenceAt` states weighted anchored convergence at each fixed root; `FirstBulkZeroSourceTranslationAt` states covariance of the zero-source actual kernel, with transported exterior ordering.
* Source-marked coefficients (Theorem 5.13 [`thm:bulk-first-step`]): `FirstBulkMarkedNormAt` is the actual Taylor kernel norm of `eq:source-marked-norm`, including scalar terms with nonzero source multi-index. Its underlying `firstBulkTupleTaylorCoefficient` uses ordinary Taylor coefficients, including `1/m!` as in the delivered marked node.
* Common witnesses: all clauses after `∀ᶠ β` use the same `D,d,L,T,a,R,C,c₁`; source-marked bounds do not choose new constants.
-/
