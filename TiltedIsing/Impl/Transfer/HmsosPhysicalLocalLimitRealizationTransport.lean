-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitOrientationDensities
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmMarkedDecoder

/-! # Borel transport between raw references and complete matchings

Construction layer for the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The reference is selected once
from all its raw edge indicators; every decoration coordinate is retained.
The inverse is defined on the exact realizable raw carrier, so there is
no default matching on unrealizable data.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The raw reference coordinates of the joint statement. -/
abbrev HmsosRawReference := (HexVertex × HexVertex) → Bool

/-- The actual full raw edge observation of a matching. -/
def hmsosRawMatchingObservation (M : PlaneHoneycombMatching) : HmsosRawReference :=
  (hmsosDiagonalMatchingObservation M : PhysicalPalmDiagonalData PUnit.{1}).1

theorem hmsosRawMatchingObservation_continuous :
    Continuous hmsosRawMatchingObservation :=
  continuous_fst.comp hmsosDiagonalMatchingObservation_continuous

/-- Every orientation, including the white endpoints, is retained by
all the black-to-white edge indicators. -/
theorem hmsosRawMatchingObservation_injective :
    Function.Injective hmsosRawMatchingObservation := by
  intro M N h
  have hb (p : HexCoord) : M.val (blackVertex p) = N.val (blackVertex p) := by
    have he := congrFun h (blackVertex p, M.mate (blackVertex p))
    have hm : (blackVertex p, M.mate (blackVertex p)) ∈
        surfacePlaquetteImage (matchingSurface M) := by
      rw [matchingSurface_image]
      exact ⟨p, rfl⟩
    have hn : (blackVertex p, M.mate (blackVertex p)) ∈
        surfacePlaquetteImage (matchingSurface N) := by
      have ht : hmsosRawMatchingObservation M
          (blackVertex p, M.mate (blackVertex p)) = true := by
        exact decide_eq_true hm
      rw [he] at ht
      exact of_decide_eq_true ht
    rw [matchingSurface_image] at hn
    obtain ⟨q, hq⟩ := hn
    have hqp : q = p := by
      have hfirst := congrArg (fun e : HexVertex × HexVertex => e.1.1) hq
      exact hfirst
    subst q
    exact planeMatching_orientation_eq_of_mate_eq M N (congrArg Prod.snd hq).symm
  apply planeMatching_ext_of_height_steps M N
  · intro p
    simp only [matchingEastStep, hb p]
  · intro p
    rw [matchingHeight_diagonal, matchingHeight_diagonal, hb p]
    omega

private theorem matchingCarrier_isClosed :
    IsClosed {f : HexVertex → Fin 3 |
      (∀ v w, quotientHex (⊥ : AddSubgroup HexCoord) v = quotientHex ⊥ w → f v = f w) ∧
      ∀ v, f (lozengeNeighbor v (f v)) = f v} := by
  have he : {f : HexVertex → Fin 3 |
      (∀ v w, quotientHex (⊥ : AddSubgroup HexCoord) v = quotientHex ⊥ w → f v = f w) ∧
      ∀ v, f (lozengeNeighbor v (f v)) = f v} =
      (⋂ v, ⋂ w, ⋂ (_ : quotientHex (⊥ : AddSubgroup HexCoord) v = quotientHex ⊥ w),
        {f | f v = f w}) ∩
      (⋂ v, ⋂ i : Fin 3, {f | f v ≠ i} ∪ {f | f (lozengeNeighbor v i) = i}) := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · rintro ⟨hper, hinv⟩
      refine ⟨hper, fun v i => ?_⟩
      by_cases hi : f v = i
      · exact Or.inr (by simpa only [hi] using hinv v)
      · exact Or.inl hi
    · rintro ⟨hper, hinv⟩
      exact ⟨hper, fun v => (hinv v (f v)).resolve_left (not_not.mpr rfl)⟩
  rw [he]
  apply IsClosed.inter
  · exact isClosed_iInter fun v => isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) (continuous_apply w)
  · apply isClosed_iInter
    intro v
    apply isClosed_iInter
    intro i
    exact ((isClopen_discrete ({i} : Set (Fin 3))).preimage
      (continuous_apply v : Continuous (fun f : HexVertex → Fin 3 => f v))).compl.1.union
      (isClosed_eq (continuous_apply (lozengeNeighbor v i)) continuous_const)

/-- Realizable raw references form a closed Borel subspace. -/
theorem hmsosRawMatchingObservation_isClosedEmbedding :
    IsClosedEmbedding hmsosRawMatchingObservation := by
  letI : CompactSpace PlaneHoneycombMatching := isCompact_iff_compactSpace.mp matchingCarrier_isClosed.isCompact
  exact hmsosRawMatchingObservation_continuous.isClosedEmbedding
    hmsosRawMatchingObservation_injective

/-- The whole realizable raw-reference carrier, without a properness or
Palm restriction. -/
abbrev HmsosRealizableRawReference := Set.range hmsosRawMatchingObservation

/-- The unique Borel matching realization, chosen once on the entire
realizable carrier. -/
def hmsosRawMatchingEquiv : PlaneHoneycombMatching ≃ᵐ HmsosRealizableRawReference :=
  hmsosRawMatchingObservation_isClosedEmbedding.measurableEmbedding.equivRange

theorem hmsosRawMatchingEquiv_encode (M : PlaneHoneycombMatching) :
    (hmsosRawMatchingEquiv M).val = hmsosRawMatchingObservation M := by
  exact congrArg Subtype.val
    (hmsosRawMatchingObservation_isClosedEmbedding.measurableEmbedding.equivRange_apply M)

theorem hmsosRawMatchingEquiv_decode (r : HmsosRealizableRawReference) :
    hmsosRawMatchingObservation (hmsosRawMatchingEquiv.symm r) = r.val := by
  rw [← hmsosRawMatchingEquiv_encode]
  exact congrArg Subtype.val (hmsosRawMatchingEquiv.apply_symm_apply r)

/-- Complete decorated matching realizations of raw reference data. -/
def hmsosDecoratedMatchingEquiv :
    (PlaneHoneycombMatching × HmsosCommonDecoration) ≃ᵐ
      (HmsosRealizableRawReference × HmsosCommonDecoration) :=
  hmsosRawMatchingEquiv.prodCongr (MeasurableEquiv.refl _)

/-- Forget only the realizability proof, retaining the exact raw data. -/
def hmsosRealizableRawData (r : HmsosRealizableRawReference × HmsosCommonDecoration) :
    HmsosCommonDiagonalData := (r.1.val, r.2)

theorem hmsosRealizableRawData_measurable : Measurable hmsosRealizableRawData :=
  (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd

/-- The transported realization law pushes forward to exactly its given
raw decorated law. This is an equality of measures, not just equality
of the reference marginal. -/
theorem hmsosPhysicalLocalLimit_realizationLaw
    (Q : Measure (HmsosRealizableRawReference × HmsosCommonDecoration)) :
    (Q.map hmsosDecoratedMatchingEquiv.symm).map
      (fun ω => (hmsosRawMatchingObservation ω.1, ω.2)) =
      Q.map hmsosRealizableRawData := by
  rw [Measure.map_map]
  · congr 1
    funext r
    exact Prod.ext (hmsosRawMatchingEquiv_decode r.1) rfl
  · exact (hmsosRawMatchingObservation_continuous.measurable.comp measurable_fst).prodMk
      measurable_snd
  · exact hmsosDecoratedMatchingEquiv.symm.measurable

/-- A total Borel realization map. Its arbitrary off-range value is
irrelevant under every law with the actual matching reference marginal. -/
def hmsosRawMatchingRealization (M₀ : PlaneHoneycombMatching)
    (r : HmsosRawReference) : PlaneHoneycombMatching :=
  letI : Nonempty PlaneHoneycombMatching := ⟨M₀⟩
  hmsosRawMatchingObservation_isClosedEmbedding.measurableEmbedding.invFun r

theorem hmsosRawMatchingRealization_measurable (M₀ : PlaneHoneycombMatching) :
    Measurable (hmsosRawMatchingRealization M₀) := by
  letI : Nonempty PlaneHoneycombMatching := ⟨M₀⟩
  exact hmsosRawMatchingObservation_isClosedEmbedding.measurableEmbedding.measurable_invFun

/-- Realization is independent of the off-range choice on every actual
raw matching observation. -/
theorem hmsosRawMatchingRealization_encode (M₀ M : PlaneHoneycombMatching) :
    hmsosRawMatchingRealization M₀ (hmsosRawMatchingObservation M) = M := by
  letI : Nonempty PlaneHoneycombMatching := ⟨M₀⟩
  exact hmsosRawMatchingObservation_isClosedEmbedding.measurableEmbedding.leftInverse_invFun M

/-- One realization of the reference, retaining the entire decoration. -/
def hmsosDecoratedRealization (M₀ : PlaneHoneycombMatching)
    (ω : HmsosCommonDiagonalData) : PlaneHoneycombMatching × HmsosCommonDecoration :=
  (hmsosRawMatchingRealization M₀ ω.1, ω.2)

theorem hmsosDecoratedRealization_measurable (M₀ : PlaneHoneycombMatching) :
    Measurable (hmsosDecoratedRealization M₀) :=
  ((hmsosRawMatchingRealization_measurable M₀).comp measurable_fst).prodMk measurable_snd

/-- The identified reference marginal puts the raw reference in the
realizable Borel set almost surely. No measurability of an existential
family-selection predicate is needed for this support assertion. -/
theorem hmsosPhysicalLocalLimit_rawReference_realizable_ae
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ω.1 ∈ Set.range hmsosRawMatchingObservation := by
  let E : Set (PhysicalPalmDiagonalData PUnit.{1}) :=
    {ω | ω.1 ∈ Set.range hmsosRawMatchingObservation}
  have hE : MeasurableSet E :=
    hmsosRawMatchingObservation_isClosedEmbedding.isClosed_range.measurableSet.preimage
      measurable_fst
  have hL : ∀ᵐ ω ∂((hmsosLozengeProbabilityLaw L).map
      hmsosDiagonalMatchingObservation : Measure (PhysicalPalmDiagonalData PUnit.{1})), ω ∈ E := by
    change ∀ᵐ ω ∂(L.measure.map hmsosDiagonalMatchingObservation), ω ∈ E
    apply (ae_map_iff (μ := L.measure)
      hmsosDiagonalMatchingObservation_continuous.measurable.aemeasurable hE).2
    exact Filter.Eventually.of_forall (fun M => ⟨M, rfl⟩)
  rw [← hmarg] at hL
  exact ae_of_ae_map hmsosForgetDecoration_continuous.measurable.aemeasurable hL

/-- Exact recovery of the RAW decorated law after the one Borel
realization. This preserves all joint reference/mark correlations. -/
theorem hmsosPhysicalLocalLimit_rawRealizationLaw
    (M₀ : PlaneHoneycombMatching)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ((Q : Measure _).map (hmsosDecoratedRealization M₀)).map
      (fun ω => (hmsosRawMatchingObservation ω.1, ω.2)) = (Q : Measure _) := by
  rw [Measure.map_map]
  · trans (Q : Measure _).map id
    · apply Measure.map_congr
      filter_upwards [hmsosPhysicalLocalLimit_rawReference_realizable_ae Q L hmarg] with ω hω
      obtain ⟨M, hM⟩ := hω
      apply Prod.ext
      · change hmsosRawMatchingObservation (hmsosRawMatchingRealization M₀ ω.1) = ω.1
        rw [← hM, hmsosRawMatchingRealization_encode]
      · rfl
    · exact Measure.map_id
  · exact (hmsosRawMatchingObservation_continuous.measurable.comp measurable_fst).prodMk
      measurable_snd
  · exact hmsosDecoratedRealization_measurable M₀

/-- The selected matching has exactly the source reference law. In
particular every proved almost-sure proper-lift assertion transfers to
this realization, without selecting separate matchings per window. -/
theorem hmsosPhysicalLocalLimit_realizedReferenceLaw
    (M₀ : PlaneHoneycombMatching)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ((Q : Measure HmsosCommonDiagonalData).map (hmsosDecoratedRealization M₀)).map Prod.fst =
      L.measure := by
  let f : PhysicalPalmDiagonalData PUnit.{1} → PlaneHoneycombMatching :=
    fun ω => hmsosRawMatchingRealization M₀ ω.1
  have hf : Measurable f := (hmsosRawMatchingRealization_measurable M₀).comp measurable_fst
  have he := congrArg (fun μ : ProbabilityMeasure (PhysicalPalmDiagonalData PUnit.{1}) =>
    (μ : Measure _).map f) hmarg
  change ((Q : Measure _).map hmsosForgetDecoration).map f =
    (L.measure.map hmsosDiagonalMatchingObservation).map f at he
  rw [Measure.map_map hf hmsosForgetDecoration_continuous.measurable,
    Measure.map_map hf hmsosDiagonalMatchingObservation_continuous.measurable] at he
  have hid : f ∘ hmsosDiagonalMatchingObservation = id := by
    funext M
    exact hmsosRawMatchingRealization_encode M₀ M
  rw [hid, Measure.map_id] at he
  rw [Measure.map_map measurable_fst (hmsosDecoratedRealization_measurable M₀)]
  exact he

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These declarations are geometric or law-transport construction helpers
for the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. They do not
register `#apply-reconstruction`, the physical-local-limit parent, or
the physical-GFF transfer parent.

* Reference, matching and family parameters range over their whole
  displayed carriers. The families retain full finite supports and
  changed-cube sets, including every sorting height.
* Every displayed finite window, coordinate, integer shift and period is
  universally quantified in the order printed in its header. A fixed
  patch embedding threshold is chosen after that patch and before all
  sufficiently large periods. This is not a uniform defect-size cutoff.
* `hshift` and `ht` express actual common-lift or tiling identities.
  Their use on canonical realizations is discharged by the proved
  rigidity and raw-matching identities. They are helper comparison
  conditions, not new premises of a source parent theorem.
* `hmono` is the actual fiber's retained physical monotonicity;
  `hsheet` is the exact faithful observation-sheet predicate.
  `hinj`, `hcover`, `href`, `hq`, `hdots`, and `hcolumns`, when present,
  are the explicitly displayed geometric or finite certificate
  conditions. The stronger embedded-window theorem discharges query
  sheet membership from canonical quotient injectivity.
* `hvalid` and `hmarg`, when present, are the support conclusion of the
  exact joint statement and the proved reference-marginal equality. No
  auxiliary stationary physical coupling is assumed.
* `hw` is precisely the actual admissible winding regime. Its positive
  first limiting slope gives divergence of the first winding; the
  second winding is unrestricted in the fixed-window injection bound.
* Each final proposition below is the exact proved conclusion: whole
  law equality, simultaneous family/observation transport, clopen cover,
  actual embedded list/spin/height agreement, or eventual canonical
  quotient injectivity, as indicated by its docstring.

### `hmsosRawMatchingObservation_continuous`

```lean
theorem hmsosRawMatchingObservation_continuous :
    Continuous hmsosRawMatchingObservation
```

### `hmsosRawMatchingObservation_injective`

```lean
theorem hmsosRawMatchingObservation_injective :
    Function.Injective hmsosRawMatchingObservation
```

### `hmsosRawMatchingObservation_isClosedEmbedding`

```lean
theorem hmsosRawMatchingObservation_isClosedEmbedding :
    IsClosedEmbedding hmsosRawMatchingObservation
```

### `hmsosRawMatchingEquiv_encode`

```lean
theorem hmsosRawMatchingEquiv_encode (M : PlaneHoneycombMatching) :
    (hmsosRawMatchingEquiv M).val = hmsosRawMatchingObservation M
```

### `hmsosRawMatchingEquiv_decode`

```lean
theorem hmsosRawMatchingEquiv_decode (r : HmsosRealizableRawReference) :
    hmsosRawMatchingObservation (hmsosRawMatchingEquiv.symm r) = r.val
```

### `hmsosRealizableRawData_measurable`

```lean
theorem hmsosRealizableRawData_measurable : Measurable hmsosRealizableRawData
```

### `hmsosPhysicalLocalLimit_realizationLaw`

```lean
theorem hmsosPhysicalLocalLimit_realizationLaw
    (Q : Measure (HmsosRealizableRawReference × HmsosCommonDecoration)) :
    (Q.map hmsosDecoratedMatchingEquiv.symm).map
      (fun ω => (hmsosRawMatchingObservation ω.1, ω.2)) =
      Q.map hmsosRealizableRawData
```

### `hmsosRawMatchingRealization_measurable`

```lean
theorem hmsosRawMatchingRealization_measurable (M₀ : PlaneHoneycombMatching) :
    Measurable (hmsosRawMatchingRealization M₀)
```

### `hmsosRawMatchingRealization_encode`

```lean
theorem hmsosRawMatchingRealization_encode (M₀ M : PlaneHoneycombMatching) :
    hmsosRawMatchingRealization M₀ (hmsosRawMatchingObservation M) = M
```

### `hmsosDecoratedRealization_measurable`

```lean
theorem hmsosDecoratedRealization_measurable (M₀ : PlaneHoneycombMatching) :
    Measurable (hmsosDecoratedRealization M₀)
```

### `hmsosPhysicalLocalLimit_rawReference_realizable_ae`

```lean
theorem hmsosPhysicalLocalLimit_rawReference_realizable_ae
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ω.1 ∈ Set.range hmsosRawMatchingObservation
```

### `hmsosPhysicalLocalLimit_rawRealizationLaw`

```lean
theorem hmsosPhysicalLocalLimit_rawRealizationLaw
    (M₀ : PlaneHoneycombMatching)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ((Q : Measure _).map (hmsosDecoratedRealization M₀)).map
      (fun ω => (hmsosRawMatchingObservation ω.1, ω.2)) = (Q : Measure _)
```

### `hmsosPhysicalLocalLimit_realizedReferenceLaw`

```lean
theorem hmsosPhysicalLocalLimit_realizedReferenceLaw
    (M₀ : PlaneHoneycombMatching)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ((Q : Measure HmsosCommonDiagonalData).map (hmsosDecoratedRealization M₀)).map Prod.fst =
      L.measure
```
-/
