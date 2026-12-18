-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceMajorant
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceUnmarked
public import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
public import TiltedIsing.Impl.RG.FirstStepFamilySourceCombinedCriterion

import Mathlib.Tactic

/-!
# The source-marked summability of the moving first step

Theorem 5.13 [`thm:bulk-first-step`] (eq:source-marked-norm: the source-dependent coefficients of the
first step are summable on the source polydisc, "including terms with no remaining
fermion field") for the moving fast covariance (Lemma 5.27 [`lem:moving-first-integration`]: "the proof of
`thm:bulk-first-step` applies uniformly to the fast part").

`movingFirstStepSourceDoubleSummable_of_smallScale_and_externalInputs` proves
`MovingFirstStepSourceDoubleSummable` (the absolute summability of the double
family input tuples × source monomials `m ≠ 0`) for every support, on the source
polydisc of the family criterion's radius, for all large `β`. The proof:

1. per tuple, the absolute `m ≠ 0` series is at most the modulus of the tuple
   coefficient at the REAL source `R`, and zero unless a vertex of the tuple carries
   a source edge (`movingSourceTupleTaylor_sourcePart_norm_le`, the majorant);
2. a tuple with a nonzero bound has its pure source vertices in `J`, so it is the
   image of a tuple of the finite carrier `FirstSourceFiniteInput J`;
3. those tuples meet the finite vertex set `X` of black endpoints of `J`, and the
   input-rooted bound (`firstStepFamilySourceCombinedSeries_inputRooted_bound`)
   with the rooted pattern series of the family criterion
   (`firstStepFamilySourceCombinedSpatialCriterion_of_smallScale_and_externalInputs`
   at field weight `1`, real source `R`) bounds their sum by `|X| M < ∞`;
4. the packing witnesses of the statement are replaced by the criterion's
   (`movingFirstSourceUnitTerm_packing_independent`).

The only premises are the honeycomb-parity and free-liquid inputs and the fat-node margin at the unit field
weight, which the matched-member tie supplies (`TiedToMatchedMemberAt`, `1 ≤ c`).
-/

@[expose] public section

open Classical Filter
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge Dimers Finset

variable [LinearOrder FieldOccurrence]
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- The inclusion of tuples of the finite carrier into tuples of the complete one. -/
def movingSourceFiniteTupleMap (J : Finset FirstSourceEdge) :
    FirstTreeInputTupleIndex (FirstSourceFiniteInput J) →
      FirstTreeInputTupleIndex FirstSourceCombinedInput :=
  fun i => ⟨i.1, firstSourceFiniteInputMap J ∘ i.2⟩

omit [LinearOrder FieldOccurrence] in
theorem firstSourceFiniteInputMap_injective (J : Finset FirstSourceEdge) :
    Function.Injective (firstSourceFiniteInputMap J) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩

omit [LinearOrder FieldOccurrence] in
theorem movingSourceFiniteTupleMap_injective (J : Finset FirstSourceEdge) :
    Function.Injective (movingSourceFiniteTupleMap J) := by
  rintro ⟨r, p⟩ ⟨r', p'⟩ h
  simp only [movingSourceFiniteTupleMap, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  have h2 := eq_of_heq h
  congr
  funext v
  exact firstSourceFiniteInputMap_injective J (congrFun h2 v)

omit [LinearOrder FieldOccurrence] in
/-- A complete tuple all of whose pure source vertices lie in `J` comes from the
finite carrier. -/
theorem movingSourceFiniteTupleMap_surj (J : Finset FirstSourceEdge)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput)
    (h : ∀ v, ∀ e, i.2 v = .inr e → e ∈ J) :
    i ∈ Set.range (movingSourceFiniteTupleMap J) := by
  have hv : ∀ v, ∃ q, firstSourceFiniteInputMap J q = i.2 v := by
    intro v
    rcases hq : i.2 v with p | e
    · exact ⟨.inl p, rfl⟩
    · exact ⟨.inr ⟨e, h v e hq⟩, rfl⟩
  exact ⟨⟨i.1, fun v => Classical.choose (hv v)⟩,
    Sigma.ext rfl (heq_of_eq (funext fun v => Classical.choose_spec (hv v)))⟩

omit [LinearOrder FieldOccurrence] in
/-- The physical edge source of the real constant source `R` on `J` has modulus at
most `R`. -/
theorem movingSource_edgeSource_real_norm_le (J : Finset FirstSourceEdge) {R : ℝ}
    (hR : 0 ≤ R) (edge : HexVertex × HexVertex) :
    ‖∑ e : J, if torusFirstStepSourceEdge e.val = edge then (R : ℂ) else 0‖ ≤ R := by
  by_cases hex : ∃ e₀ : J, torusFirstStepSourceEdge e₀.val = edge
  · obtain ⟨e₀, rfl⟩ := hex
    rw [Finset.sum_eq_single e₀]
    · simp [abs_of_nonneg hR]
    · intro b _ hb
      rw [ite_eq_right_iff]
      intro hbe
      exact absurd (Subtype.ext (torusFirstStepSourceEdge_injective hbe)) hb
    · simp
  · push Not at hex
    rw [Finset.sum_eq_zero fun b _ => by simp [hex b]]
    simpa using hR

omit [LinearOrder FieldOccurrence] in
/-- A finite-carrier input carrying a source edge of `J` has the black endpoint of
that edge in its support. -/
theorem movingSourceInputMeets_support (J : Finset FirstSourceEdge)
    (q : FirstSourceFiniteInput J) (hq : movingSourceInputMeets J (firstSourceFiniteInputMap J q)) :
    ∃ x ∈ J.image (fun e => firstTreePatchVertexEquiv (blackVertex e.1)),
      x ∈ (rgPlanarPatternSupportFinset
        (firstSourceCombinedPattern (firstSourceFiniteInputMap J q))).image
          firstTreePatchVertexEquiv := by
  rcases q with p | ⟨e, he⟩
  · obtain ⟨e, hePat, heJ⟩ := hq
    refine ⟨firstTreePatchVertexEquiv (blackVertex e.1), Finset.mem_image_of_mem _ heJ,
      Finset.mem_image_of_mem _ ?_⟩
    have hmem : torusFirstStepSourceEdge e ∈ rgPlanarPatternEdges p.1 := by
      simpa [movingSourcePatternEdges] using hePat
    show blackVertex e.1 ∈ rgPlanarPatternSupportFinset p.1
    unfold rgPlanarPatternSupportFinset
    exact Finset.mem_biUnion.mpr ⟨_, hmem, by simp [torusFirstStepSourceEdge]⟩
  · refine ⟨firstTreePatchVertexEquiv (blackVertex e.1), Finset.mem_image_of_mem _ he,
      Finset.mem_image_of_mem _ ?_⟩
    show blackVertex e.1 ∈ rgPlanarPatternSupportFinset (firstSourceFreePattern e)
    rw [firstSourceFreePattern_support]
    simp [firstSourceFreeSupport]

/-- **The source-marked summability of the moving first step** (Theorem 5.13 [`thm:bulk-first-step`] with
Lemma 5.27 [`lem:moving-first-integration`]), PROVEN UNDER the honeycomb-parity and free-liquid inputs and the fat-node margin at unit field weight:
there is a source radius `R > 0` such that for all large `β`, every split
certificate, packing witnesses, site enumeration, family member and finite source
set `J`, the double family of the moving source expansion is absolutely summable on
the open source polydisc of radius `R`, for every physical support (the field-free
support `S = ∅` included). -/
theorem movingFirstStepSourceDoubleSummable_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * 1) * Real.sqrt C.scale ≤
      freeDimerPressure K.weights / 32) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange, ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ)) (y : ι)
        (J : Finset FirstSourceEdge),
        MovingFirstStepSourceDoubleSummable Q K L T sites y R J := by
  obtain ⟨u, a, R, hu, ha, _h2a, _ha1, hR, _hR1, L₀, T₀, M, hM, hev⟩ :=
    firstStepFamilySourceCombinedSpatialCriterion_of_smallScale_and_externalInputs
      hexistence hparity K F 1 zero_le_one hsmall
  refine ⟨R, hR, ?_⟩
  filter_upwards [hev] with β hβev
  intro hβ ξ hξ Q L T sites y J A hA S _hS
  obtain ⟨W, B, hgram, _⟩ := firstStepFamily_uniformGram K.covariance K.weights u hu y
  obtain ⟨hdet, hseries⟩ := hβev hβ ξ hξ Q y W B hgram (fun _ => 1) (fun _ => by simp)
  -- the real source `R` on `J`
  have hroot := hseries J
    (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then (R : ℂ) else 0)
    (fun e => if h : e ∈ J then (R : ℂ) else 0)
    (fun edge => movingSource_edgeSource_real_norm_le J hR.le edge)
    (fun e he => by rw [dif_pos he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR])
  -- the input-rooted bound on the finite carrier
  obtain ⟨d, hd⟩ : ∃ d, d = firstTreeSupportWindowSize sites S := ⟨_, rfl⟩
  have hinj : Function.Injective (firstTreeWindowSite sites d) :=
    fun j k h => Fin.ext (sites.injective h)
  obtain ⟨X, hX⟩ : ∃ X : Finset HexVertex,
      X = J.image (fun e => firstTreePatchVertexEquiv (blackVertex e.1)) := ⟨_, rfl⟩
  have hrooted := firstStepFamilySourceCombinedSeries_inputRooted_bound
    (firstSourceFiniteInputMap J)
    (movingFirstSourceCoefficient Q K.weights J (fun _ => (R : ℂ)) ∘ firstSourceFiniteInputMap J)
    L₀ T₀ K y a 1 ha.le C.externalExponent_pos.le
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
  -- the per-tuple bound `g`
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
  -- the double family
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
  split_ifs <;> simp [norm_mul]

end TiltedIsing.Impl.RG

/-!
## `movingFirstStepSourceDoubleSummable_of_smallScale_and_externalInputs`

```lean
theorem movingFirstStepSourceDoubleSummable_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * 1) * Real.sqrt C.scale ≤
      freeDimerPressure K.weights / 32) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange, ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ)) (y : ι)
        (J : Finset FirstSourceEdge),
        MovingFirstStepSourceDoubleSummable Q K L T sites y R J
```

* Source: eq. (5.10) [`eq:source-marked-norm`], Theorem 5.13 [`thm:bulk-first-step`] ("including terms with no
  remaining fermion field"), for the moving fast covariance, Lemma 5.27 [`lem:moving-first-integration`]; the
  input-rooted volume factor of the fixed step, Step 5 of the proof of Proposition 5.12 [`st:first-trees`].
* Quantifiers: `R` (the family criterion's source radius) before the temperature
  filter; then every certificate, packing, site enumeration, member, finite
  source set; inside `MovingFirstStepSourceDoubleSummable`: every `A` with
  `‖A e‖ < R` and every physical support `S` (the field-free `S = ∅` included).
* Constants: `R` depends on `K` (its constants and weights) and `F` only.
* Premises: the honeycomb-parity and free-liquid inputs (`hexistence`, `hparity`: the external inputs of
  every first-step criterion in the repository) and `hsmall`, the fat-node margin
  at unit field weight. `hsmall` is discharged for the cutoff family of a
  matched-member tie by `TiedToMatchedMemberAt.unitMargin` (the C pin with
  `1 ≤ c`); `TiedToMatchedMemberAt.sourceExpansion_of_externalInputs` combines both
  with `movingFirstStepSignedSourceExpansion_of_summable`.
* PROVEN UNDER the honeycomb-parity and free-liquid inputs (conditional helper name `_of_smallScale_and_externalInputs`).
-/
