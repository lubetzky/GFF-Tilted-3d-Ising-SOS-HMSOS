-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSliceCriterion
public import TiltedIsing.Impl.RG.CoefficientRgMatchedSourceProducer

import Mathlib.Tactic

/-!
# The source-marked summability of the moving first step, uniformly over the slices

Theorem 5.13 [`thm:bulk-first-step`] (eq. (5.10) [`eq:source-marked-norm`]) for the moving fast covariance (Lemma 5.27 [`lem:moving-first-integration`]), with
the coefficients of the slices `F.slice β` of a `TemperatureIndexedFamily` at their own
temperature (Definition 4.3 [`def:rg-admissible`]).

`movingFirstStepSourceDoubleSummable_slice_of_smallScale_and_externalInputs` is
`movingFirstStepSourceDoubleSummable_of_smallScale_and_externalInputs` with the same proof,
fed by the slice version of the mixed-source tree criterion
(`firstStepFamilySourceCombinedSpatialCriterion_slice_of_smallScale_and_externalInputs`):
the source radius `R` is chosen before `β`, and the threshold is uniform over the slices.

`sourceExpansion_slice_of_tiedFamily` applies it to the cutoff family `Kf` of the
matched-member ties of `MatchedBulkFlowStatement` (all chosen before `β₀`, with the
slice `F.slice β` at the tie's `β`): the fat-node margin at unit field weight is read off
any one tie (`TiedToMatchedMemberAt.unitMargin`), so the radius depends on `Kf` and `F` only.
-/

@[expose] public section

open Classical Filter
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge Dimers Finset

variable [LinearOrder FieldOccurrence]
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- A finite-carrier tree bound gives absolute joint summability of the
physical Taylor coefficients (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Theorem 5.13 [`thm:bulk-first-step`]).
The rooted criterion is evaluated at the real source radius on the
finite source set; the resulting series allows arbitrary packing. -/
theorem movingFirstStepSourceDoubleSummable_of_finiteCarrierCriterion
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C)
    (L₀ L : ℕ+) (T₀ T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (J : Finset FirstSourceEdge)
    {a u R : ℝ} (ha : 0 ≤ a) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation K.covariance K.weights y
      (3 * C.ordinaryMass) u W B)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q K.weights (fun _ => 1) p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L₀ T₀ p).2.2 K.weights).det ≠ 0)
    (hroot : ∀ root : HexVertex,
      firstTreePatternSeries
        (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
          (firstSourceCombinedData L₀ T₀ (firstSourceFiniteInputMap J p)).2.2)
        (firstStepFamilySourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L₀ T₀ K y a 1
          (firstSourceCombinedCoefficient Q K.weights (fun _ => 1)
            (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then (R : ℂ) else 0)
            J (fun e => if e ∈ J then (R : ℂ) else 0) ∘ firstSourceFiniteInputMap J) W B)
        (firstStepFamilyEndpointEdges K (2 * a)) root ≤ M) :
    MovingFirstStepSourceDoubleSummable Q K L T sites y R J := by
  intro A hA S _hS
  obtain ⟨d, hd⟩ : ∃ d, d = firstTreeSupportWindowSize sites S := ⟨_, rfl⟩
  have hinj : Function.Injective (firstTreeWindowSite sites d) :=
    fun j k h => Fin.ext (sites.injective h)
  obtain ⟨X, hX⟩ : ∃ X : Finset HexVertex,
      X = J.image (fun e => firstTreePatchVertexEquiv (blackVertex e.1)) := ⟨_, rfl⟩
  have hrooted := firstStepFamilySourceCombinedSeries_inputRooted_bound
    (firstSourceFiniteInputMap J)
    (movingFirstSourceCoefficient Q K.weights J (fun _ => (R : ℂ)) ∘ firstSourceFiniteInputMap J)
    L₀ T₀ K y a 1 ha C.externalExponent_pos.le
    zero_le_one (K.external_summable y) (firstTreeWindowSite sites d) hinj
    (3 * C.ordinaryMass) u W B hgram
    (fun p hp => firstSourceCombinedCoefficient_active_det Q L₀ T₀ K.weights (fun _ => 1)
      _ J _ hdet (firstSourceFiniteInputMap J p) hp)
    X M (fun root => by
      have h := hroot root
      rw [funext fun p => firstSourceCombinedPattern_support L₀ T₀ (firstSourceFiniteInputMap J p)]
        at h
      exact h)
  have hHne := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hM) hrooted
  have hHsum := ENNReal.summable_toReal hHne
  obtain ⟨g, hg⟩ : ∃ g : FirstTreeInputTupleIndex FirstSourceCombinedInput → ℝ, g = fun i =>
      (if ∃ v, movingSourceInputMeets J (i.2 v) then
        ‖∏ v, movingFirstSourceCoefficient Q K.weights J (fun _ => (R : ℂ)) (i.2 v)‖ else 0) *
        ‖(monomialBasis d).coord (firstTreeWindowLabels sites d S)
          (movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites d) i)‖ := ⟨_, rfl⟩
  have hgnn : ∀ i, 0 ≤ g i := fun i => by
    rw [hg]; exact mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _)
  have hvanish : ∀ i ∉ Set.range (movingSourceFiniteTupleMap J), g i = 0 := by
    intro i hi
    have hex : ∃ v, ∃ e, i.2 v = .inr e ∧ e ∉ J := by
      by_contra hcon
      push Not at hcon
      exact hi (movingSourceFiniteTupleMap_surj J i fun v e he => hcon v e he)
    obtain ⟨v, e, hve, heJ⟩ := hex
    have h0 : ∏ v, movingFirstSourceCoefficient Q K.weights J (fun _ => (R : ℂ)) (i.2 v) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [hve, movingFirstSourceCoefficient_inr]
      simp [movingSourceExtend, heJ]
    rw [hg]
    simp only [h0, norm_zero, ite_self, zero_mul]
  have hgle : ∀ i, g (movingSourceFiniteTupleMap J i) ≤ (if ∃ v, ∃ x ∈ X, x ∈
        (rgPlanarPatternSupportFinset (firstSourceCombinedPattern
          (firstSourceFiniteInputMap J (i.2 v)))).image firstTreePatchVertexEquiv then
      ∑ U : Finset (Fin (2*d)), ENNReal.ofReal ‖(monomialBasis d).coord U
        (firstStepFamilySourceCombinedSeriesTerm (firstSourceFiniteInputMap J)
          (movingFirstSourceCoefficient Q K.weights J (fun _ => (R : ℂ)) ∘
            firstSourceFiniteInputMap J) L₀ T₀ K y 1 (firstTreeWindowSite sites d) i)‖
      else 0).toReal := by
    intro i
    rw [hg]
    dsimp only
    split_ifs with hm hXm
    · rw [ENNReal.toReal_sum fun U _ => ENNReal.ofReal_ne_top]
      simp only [ENNReal.toReal_ofReal (norm_nonneg _)]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun U => ‖(monomialBasis d).coord U
        (firstStepFamilySourceCombinedSeriesTerm (firstSourceFiniteInputMap J)
          (movingFirstSourceCoefficient Q K.weights J (fun _ => (R : ℂ)) ∘
            firstSourceFiniteInputMap J) L₀ T₀ K y 1 (firstTreeWindowSite sites d) i)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ (firstTreeWindowLabels sites d S)))
      rw [movingFirstSourceUnitTerm_packing_independent L₀ L T₀ T K y, ← norm_smul,
        ← map_smul, ← movingFirstSourceSeriesTerm_eq_smul]
      rfl
    · exfalso
      obtain ⟨v, hv⟩ := hm
      exact hXm ⟨v, hX ▸ movingSourceInputMeets_support J (i.2 v) hv⟩
    · simp
    · simp
  have hgsum : Summable g := by
    rw [← (movingSourceFiniteTupleMap_injective J).summable_iff hvanish]
    exact Summable.of_nonneg_of_le (fun i => hgnn _) hgle hHsum
  have hA' : ∀ e, ‖A e‖ ≤ R := fun e => (hA e).le
  have hprod : Summable fun z : FirstTreeInputTupleIndex FirstSourceCombinedInput ×
      CoefficientRgFirstStepPlanarMultiIndex =>
      ‖movingSourceTupleSourceTerm Q K.weights J A z.2 z.1‖ *
        ‖(monomialBasis d).coord (firstTreeWindowLabels sites d S)
          (movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites d) z.1)‖ := by
    refine (summable_prod_of_nonneg fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _)).mpr
      ⟨fun i => ?_, ?_⟩
    · have h1 := (movingSourceTupleTaylor_sourcePart_norm_le Q K.weights J A R hA' i).1
      exact h1.mul_right ‖(monomialBasis d).coord (firstTreeWindowLabels sites d S)
        (movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites d) i)‖
    · refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i => ?_) hgsum
      dsimp only
      rw [tsum_mul_right, hg]
      exact mul_le_mul_of_nonneg_right
        (movingSourceTupleTaylor_sourcePart_norm_le Q K.weights J A R hA' i).2 (norm_nonneg _)
  refine Summable.of_norm (hprod.congr fun z => ?_)
  subst hd
  unfold movingSourceDoubleTerm movingSourceTupleSourceTerm
  split_ifs <;> simp

/-- **The source-marked summability of the moving first step, uniformly over the slices**
(Theorem 5.13 [`thm:bulk-first-step`] with Lemma 5.27 [`lem:moving-first-integration`]), PROVEN UNDER the free-liquid and honeycomb-parity inputs and the fat-node margin
at unit field weight: there is a source radius `R > 0`, chosen before `β`, such that for all
large `β`, every split certificate of the slice `F.slice β` at `β`, packing witnesses, site
enumeration, family member and finite source set `J`, the double family of the moving source
expansion is absolutely summable on the open source polydisc of radius `R`, for every
physical support. -/
theorem movingFirstStepSourceDoubleSummable_slice_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : FirstStepFamilyData ι C) (F : TemperatureIndexedFamily Ξ)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * 1) * Real.sqrt C.scale ≤
      freeDimerPressure K.weights / 32) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange, ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ)) (y : ι)
        (J : Finset FirstSourceEdge),
        MovingFirstStepSourceDoubleSummable Q K L T sites y R J := by
  obtain ⟨u, a, R, hu, ha, _h2a, _ha1, hR, _hR1, L₀, T₀, M, hM, hev⟩ :=
    firstStepFamilySourceCombinedSpatialCriterion_slice_of_smallScale_and_externalInputs
      hexistence hparity K F 1 zero_le_one hsmall
  refine ⟨R, hR, ?_⟩
  filter_upwards [hev] with β hβev
  intro hβ ξ hξ Q L T sites y J
  obtain ⟨W, B, hgram, _⟩ := firstStepFamily_uniformGram K.covariance K.weights u hu y
  obtain ⟨hdet, hseries⟩ := hβev hβ ξ hξ Q y W B hgram (fun _ => 1) (fun _ => by simp)
  -- the real source `R` on `J`
  have hroot := hseries J
    (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then (R : ℂ) else 0)
    (fun e => if h : e ∈ J then (R : ℂ) else 0)
    (fun edge => movingSource_edgeSource_real_norm_le J hR.le edge)
    (fun e he => by simp [he, abs_of_pos hR])
  exact movingFirstStepSourceDoubleSummable_of_finiteCarrierCriterion
    Q K L₀ L T₀ T sites y J ha.le hM W B hgram hdet hroot

/-- **The moving source expansion along a family of matched-member ties, uniformly over the
slices** (Theorem 5.13 [`thm:bulk-first-step`] with Lemma 5.27 [`lem:moving-first-integration`]), PROVEN UNDER the free-liquid and honeycomb-parity inputs: if, for every
`β ≥ β₀`, every point of the slice's temperature and parameter ranges carries a matched
flow tied to the slice `F.slice β` with the common cutoff family `Kf` (the shape of
`MatchedBulkFlowStatement`), then there is a source radius `R > 0` such that for all large
`β` the expansion of the moving source part in source monomials holds for every
certificate of the slice at `β`, packing, site enumeration, member and finite source set.
The fat-node margin at unit field weight is read off any one tie (`unitMargin`); when no
tie exists past `β₀` the conclusion is vacuous past `β₀`. -/
theorem movingFirstStepSignedSourceExpansion_slice_of_tiedFamily
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ) (w : LiquidHoneycombWeights)
    {s : {x : ℝ // 0 < x}} {b : ℝ} {a c r : {x : ℝ // 0 < x}} {Cf : FirstStepFamilyConstants}
    {Kf : FirstStepFamilyData (DressedSourceParameter s.val b) Cf} {β₀ : ℝ}
    (htie : ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∃ (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) (O : CoefficientRgMatchedBulkFlowOutput D κ ρ),
        O.TiedToMatchedMemberAt (F.slice β) β hβ ξ hξ w s b a c r Cf Kf) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
        (y : DressedSourceParameter s.val b) (J : Finset FirstSourceEdge),
        MovingFirstStepSignedSourceExpansion Q Kf L T sites y R J := by
  by_cases hex : ∃ β, β₀ ≤ β ∧ ∃ _ : β ∈ (F.slice β).betaRange,
      ∃ ξ : Ξ, ξ ∈ (F.slice β).parameterRange
  · obtain ⟨β, hβ₀, hβ, ξ, hξ⟩ := hex
    obtain ⟨D, κ, ρ, O, h⟩ := htie β hβ₀ hβ ξ hξ
    obtain ⟨R, hR, hev⟩ := movingFirstStepSourceDoubleSummable_slice_of_smallScale_and_externalInputs
      hexistence hparity Kf F h.unitMargin
    refine ⟨R, hR, ?_⟩
    filter_upwards [hev] with β' h'
    intro hβ' ξ' hξ' Q L T sites y J
    exact movingFirstStepSignedSourceExpansion_of_summable Q Kf L T sites y R J
      (h' hβ' ξ' hξ' Q L T sites y J)
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_ge_atTop β₀] with β hβ₀
    intro hβ ξ hξ
    exact absurd ⟨β, hβ₀, hβ, ξ, hξ⟩ hex

/-- **`thm:matched-bulk-flow` with the uniform moving source expansion** (Theorem 5.29 [`thm:matched-bulk-flow`] with Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]), PROVEN UNDER `MatchedBulkFlowStatement` and the free-liquid and honeycomb-parity
inputs: the conclusion of `MatchedBulkFlowStatement` (same witnesses, same
conjuncts) together with ONE source radius `R > 0`, chosen with the witnesses before `β₀`,
on which the moving source expansion of the tied cutoff family `Kf` holds at the tie's
`β` for every certificate of the slice `F.slice β`. A conditional helper; not a source
result. -/
theorem MatchedBulkFlowStatement.sourceExpansion_slice_of_externalInputs
    (hM : MatchedBulkFlowStatement)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : TemperatureIndexedFamily (ℝ × ℝ)) :
    ∃ Cd cd Cu rDecay : ℝ, 0 < Cd ∧ 0 < cd ∧ 0 < Cu ∧ 0 < rDecay ∧
    ∃ (s₀ : {x : ℝ // 0 < x}) (bStar κ ρ ε : ℝ) (a c r : {x : ℝ // 0 < x}),
    ∃ (Cf : FirstStepFamilyConstants)
      (Kf : FirstStepFamilyData (DressedSourceParameter s₀.val bStar) Cf),
    ∃ R : ℝ, 0 < R ∧
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : ℝ × ℝ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
        (∃ D : AdaptedInfraredCutoffData,
        ∃ O : CoefficientRgMatchedBulkFlowOutput D κ ρ,
          O.beta = β ∧ O.dispersionWeights = w ∧
            O.movingConstant = Cd ∧ O.movingExponent = cd ∧
            O.epsilon = ε ∧ O.flow.delta ≤ O.dBeta ∧ O.EndpointBudgetTied ∧
            O.UniformBounds Cu rDecay ∧
            O.FreeDifferentialIsGradient ∧
            O.FlowIsCausal ∧
            O.flow.dispersion = O.dispersion ∧
            O.actualInitialQuadratic = O.criticalInitialQuadratic ∧
            O.ShellMatched ∧
            O.TiedToMatchedMemberAt (F.slice β) β hβ ξ hξ w s₀ bStar a c r Cf Kf) ∧
        ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
        ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
          (y : DressedSourceParameter s₀.val bStar) (J : Finset FirstSourceEdge),
          MovingFirstStepSignedSourceExpansion Q Kf L T sites y R J := by
  obtain ⟨Cd, cd, Cu, rD, hCd, hcd, hCu, hrD, s₀, bStar, κ, ρ, ε, a, c, r, Cf, Kf, β₀, hβ₀, hflow⟩ :=
    hM w F
  obtain ⟨R, hR, hev⟩ := movingFirstStepSignedSourceExpansion_slice_of_tiedFamily
    hexistence hparity F w (β₀ := β₀) fun β hβ' hβ ξ hξ => by
      obtain ⟨D, O, _, _, _, _, _, _, _, _, _, _, _, _, _, htie⟩ := hflow β hβ' hβ ξ hξ
      exact ⟨D, κ, ρ, O, htie⟩
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.1 hev
  refine ⟨Cd, cd, Cu, rD, hCd, hcd, hCu, hrD, s₀, bStar, κ, ρ, ε, a, c, r, Cf, Kf, R, hR,
    max β₀ β₁, lt_max_of_lt_left hβ₀, fun β hβ hβr ξ hξ => ⟨hflow β (le_of_max_le_left hβ) hβr ξ hξ,
      hβ₁ β (le_of_max_le_right hβ) hβr ξ hξ⟩⟩

end TiltedIsing.Impl.RG

/-!
## `movingFirstStepSourceDoubleSummable_slice_of_smallScale_and_externalInputs`

```lean
theorem movingFirstStepSourceDoubleSummable_slice_of_smallScale_and_externalInputs
 {Ξ : Type} [TopologicalSpace Ξ]
 (hexistence: FreeLiquidLawExistenceInput) (hparity: HoneycombTorusParitySignInput)
 (K: FirstStepFamilyData ι C) (F: TemperatureIndexedFamily Ξ)
 (hsmall: firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * 1) * Real.sqrt C.scale ≤
 freeDimerPressure K.weights / 32):
 ∃ R: ℝ, 0 < R ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
 ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
 ∀ Q: RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
 ∀ (L: ℕ+) (T: Dimers.PlaneHoneycombMatching) (sites: ℕ ≃ (ℤ × ℤ)) (y: ι)
 (J: Finset FirstSourceEdge),
 MovingFirstStepSourceDoubleSummable Q K L T sites y R J
```

* Source: eq. (5.10) [`eq:source-marked-norm`], Theorem 5.13 [`thm:bulk-first-step`], for the moving fast covariance (Lemma 5.27 [`lem:moving-first-integration`]),
 with the coefficients of the slice at its own temperature (Definition 4.3 [`def:rg-admissible`]).
* Quantifiers: `R` before the temperature filter; uniform over the slices.
* PROVEN UNDER the honeycomb-parity and free-liquid inputs and `hsmall` (discharged by `TiedToMatchedMemberAt.unitMargin`).

## `movingFirstStepSignedSourceExpansion_slice_of_tiedFamily`

* Hypothesis `htie`: for every `β ≥ β₀` and every point of the slice's ranges, a matched flow
 tied to `F.slice β` with the common `s, b, a, c, r, Cf, Kf` (the shape of the conclusion of
 `MatchedBulkFlowStatement`). Conclusion: `∃ R > 0, ∀ᶠ β`, the moving source expansion
 `MovingFirstStepSignedSourceExpansion Q Kf L T sites y R J` for every certificate of the
 slice. PROVEN UNDER the honeycomb-parity and free-liquid inputs and `htie`.

## `MatchedBulkFlowStatement.sourceExpansion_slice_of_externalInputs`

* `MatchedBulkFlowStatement → ∀ w F,` the same witnesses `Cd cd Cu s₀ b⋆ κ ρ ε a c r Cf Kf`,
 ONE radius `R > 0` and `β₀ > 0` (all before `β`), and for `β ≥ β₀`: the conjuncts of
 `MatchedBulkFlowStatement` AND the expansion for every certificate of `F.slice β`.
* Conditional helper (`_of_` name), not a source result: its premises are the (unproved)
 `MatchedBulkFlowStatement` and the honeycomb-parity and free-liquid inputs.
-/
