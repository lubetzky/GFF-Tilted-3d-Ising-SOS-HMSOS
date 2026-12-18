-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCanonicalCovariance
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDecoratedPalmAction

/-! # Ergodicity of the actual decoded common-root coupling

See the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The complete decorated Palm
carrier is used throughout; reference ergodicity alone is insufficient.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The physical pair as a measurable function of a realized decorated matching. -/
def hmsosDecodedDecoratedPair (ω : PlaneHoneycombMatching × HmsosCommonDecoration) :
    (HexCoord → ℤ) × (HexCoord → ℤ) := hmsosDecodedCommonPair (hmsosEncodeDecoratedMatching ω)

theorem hmsosDecodedDecoratedPair_measurable : Measurable hmsosDecodedDecoratedPair :=
  hmsosDecodedCommonPair_measurable.comp hmsosEncodeDecoratedMatching_measurable

/-- The raw origin cylinder records exactly the reference's horizontal orientation. -/
theorem hmsosEncodeDecoratedMatching_palm_iff (ω : PlaneHoneycombMatching × HmsosCommonDecoration) :
    hmsosEncodeDecoratedMatching ω ∈ physicalPalmCylinder HmsosCommonDecoration ↔
      ω.1.val (blackVertex 0) = 2 := by
  constructor
  · exact hmsosRawMatchingObservation_horizontal ω.1 ω.2
  · intro h
    change decide ((blackVertex 0,whiteVertex 0) ∈ surfacePlaquetteImage (matchingSurface ω.1)) = true
    apply decide_eq_true
    rw [hmsosMatchingSurface_edge_iff]
    refine ⟨rfl,?_⟩
    change whiteVertex 0 = lozengeNeighbor (blackVertex 0) (ω.1.val (blackVertex 0))
    rw [h]
    rfl

/-- Under the actual law, properness identifies the raw root cylinder
with the complete decorated Palm section. -/
theorem hmsosDecoratedPalmSection_eq_rawPalm_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    hmsosDecoratedPalmSection =ᵐ[(hmsosCanonicalRealizationLaw M₀ Q : Measure _)]
      hmsosEncodeDecoratedMatching ⁻¹' physicalPalmCylinder HmsosCommonDecoration := by
  have hp := physicalPalmSection_eq_rootEvent_ae L boundedBirkhoffInput_holds
  have hr : MeasurableSet {M : PlaneHoneycombMatching | M.val (blackVertex 0) = 2} :=
    (measurableSet_singleton 2).preimage
      ((measurable_pi_apply (blackVertex 0)).comp measurable_subtype_coe)
  have hset : MeasurableSet {M : PlaneHoneycombMatching |
      (M ∈ physicalPalmSection) ↔ M.val (blackVertex 0) = 2} :=
    physicalPalmSection_measurable.iff hr
  have hL : ((hmsosCanonicalRealizationLaw M₀ Q : Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).map Prod.fst) = L.measure :=
    hmsosPhysicalLocalLimit_realizedReferenceLaw M₀ Q L hmarg
  have hprop : ∀ᵐ M ∂L.measure,(M ∈ physicalPalmSection) ↔ M.val (blackVertex 0) = 2 := by
    filter_upwards [hp] with M hM
    exact Iff.of_eq hM
  rw [← hL] at hprop
  have hc := (ae_map_iff measurable_fst.aemeasurable hset).mp hprop
  filter_upwards [hc] with ω hω
  exact propext (hω.trans (hmsosEncodeDecoratedMatching_palm_iff ω).symm)

/-- Positive conditioning is normalized restriction, with the original mass. -/
theorem hmsosConditionMeasure_eq {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (μ : ProbabilityMeasure Ω) (A : Set Ω) (hp : 0 < μ A) :
    (conditionProbabilityMeasure μ A : Measure Ω) =
      ((μ : Measure Ω) A)⁻¹ • (μ : Measure Ω).restrict A := by
  have hn : μ.toFiniteMeasure.restrict A ≠ 0 := by
    rw [FiniteMeasure.restrict_nonzero_iff]
    exact hp.ne'
  rw [conditionProbabilityMeasure,FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hn]
  have hm : (μ.toFiniteMeasure.restrict A).mass = μ A := by
    simp only [FiniteMeasure.restrict_mass]
    rfl
  rw [hm]
  ext E hE
  change ((μ A)⁻¹ : NNReal) • (μ : Measure Ω).restrict A E = _
  rw [ENNReal.smul_def,ENNReal.coe_inv,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  · rfl
  · exact hp.ne'

/-- The decoded law is the normalized pushforward of the entire decorated
Palm section, with no hidden conditional coupling. -/
theorem hmsosDecodedPhysicalCoupling_decoratedPalm
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) :
    (hmsosDecodedPhysicalCoupling Q : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) =
      ((Q : Measure HmsosCommonDiagonalData) (physicalPalmCylinder HmsosCommonDecoration))⁻¹ •
        (((hmsosCanonicalRealizationLaw M₀ Q : Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).comap
          ((↑) : HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration))).map
          (fun x => hmsosDecodedDecoratedPair x.val)) := by
  have henc : (hmsosCanonicalRealizationLaw M₀ Q : Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).map
      hmsosEncodeDecoratedMatching = (Q : Measure HmsosCommonDiagonalData) :=
    congrArg Subtype.val (hmsosCanonicalRealizationLaw_encode M₀ Q L hmarg)
  change ((conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration) : Measure _).map
    hmsosDecodedCommonPair) = _
  rw [hmsosConditionMeasure_eq Q _ hpos,Measure.map_smul _ hmsosDecodedCommonPair_measurable.aemeasurable]
  congr 1
  rw [← henc,Measure.restrict_map hmsosEncodeDecoratedMatching_measurable
    (physicalPalmCylinder_isClopen (Decoration := HmsosCommonDecoration)).2.measurableSet,
    ← Measure.restrict_congr_set (hmsosDecoratedPalmSection_eq_rawPalm_ae M₀ Q L hmarg)]
  rw [← map_comap_subtype_coe hmsosDecoratedPalmSection_measurable,
    Measure.map_map hmsosEncodeDecoratedMatching_measurable measurable_subtype_coe,
    Measure.map_map hmsosDecodedCommonPair_measurable
      (hmsosEncodeDecoratedMatching_measurable.comp measurable_subtype_coe)]
  rfl

/-- Geometric covariance holds almost surely on the complete decorated
Palm section. The covariance event is measurable, so no measurability
of a chosen infinite-family witness is assumed. -/
theorem hmsosDecodedDecoratedPair_palm_covariant_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure _),HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) (v : HexCoord) :
    ∀ᵐ x ∂((hmsosCanonicalRealizationLaw M₀ Q : Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).comap
      ((↑) : HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration))),
      hmsosDecodedDecoratedPair (hmsosDecoratedPalmTranslate v x).val =
        hmsosPhysicalPairShift v (hmsosDecodedDecoratedPair x.val) := by
  let bad : Set HmsosDecoratedPalmSample := {x |
    hmsosDecodedDecoratedPair (hmsosDecoratedPalmTranslate v x).val ≠
      hmsosPhysicalPairShift v (hmsosDecodedDecoratedPair x.val)}
  have hb : MeasurableSet bad := by
    have h1 := hmsosDecodedDecoratedPair_measurable.comp
      (measurable_subtype_coe.comp (hmsosDecoratedPalmTranslate_measurable M₀ v))
    have h2 : Measurable (fun x : HmsosDecoratedPalmSample =>
        hmsosPhysicalPairShift v (hmsosDecodedDecoratedPair x.val)) :=
      (hmsosPhysicalPairShift_continuous v).measurable.comp
      (hmsosDecodedDecoratedPair_measurable.comp measurable_subtype_coe)
    exact (measurableSet_eq_fun h1 h2).compl
  have hi : MeasurableSet (((↑) : HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration)) '' bad) :=
    (MeasurableEmbedding.subtype_coe hmsosDecoratedPalmSection_measurable).measurableSet_image.mpr hb
  have hraw : ∀ᵐ ω ∂(Q : Measure _),hmsosDecoratedRealization M₀ ω ∉
      ((↑) : HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration)) '' bad := by
    filter_upwards [hmsosPhysicalLocalLimit_canonicalPatchCover_ae M₀ Q hvalid L hmarg] with ω hω
    rintro ⟨x,hx,he⟩
    have hc : HmsosCanonicalPlanarData x.val.1 x.val.2 := by
      rw [he]
      exact hω.1
    obtain ⟨he',σ,hD⟩ := hc
    apply hx
    change hmsosDecodedCommonPair (hmsosEncodeDecoratedMatching
      (hmsosDecoratedMatchingTranslate (hmsosDecoratedPalmAnchor v x) x.val)) = _
    rw [hmsosDecoratedMatchingTranslate_encode]
    exact hmsosDecodedCommonPair_physicalReroot x.val.1 he' x.property.2 σ x.val.2 hD v
  have hC := (ae_map_iff (hmsosDecoratedRealization_measurable M₀).aemeasurable hi.compl).mpr hraw
  have hS := (ae_restrict_iff_subtype hmsosDecoratedPalmSection_measurable).mp (ae_restrict_of_ae hC)
  filter_upwards [hS] with x hx
  by_contra hn
  exact hx ⟨x,hn,rfl⟩

/-- The decoded physical coupling is ergodic under genuine physical
translations followed by common reference rerooting. -/
theorem hmsosDecodedPhysicalCoupling_ergodic
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : HmsosStationaryMixingDiagonalLaw Q)
    (hvalid : ∀ᵐ ω ∂(Q : Measure _), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration))
    (E : Set ((HexCoord → ℤ) × (HexCoord → ℤ))) (hE : MeasurableSet E)
    (hinv : ∀ v,hmsosPhysicalPairShift v ⁻¹' E = E) :
    (hmsosDecodedPhysicalCoupling Q : Measure _) E = 0 ∨
      (hmsosDecodedPhysicalCoupling Q : Measure _) Eᶜ = 0 := by
  let g : HmsosDecoratedPalmSample → ((HexCoord → ℤ) × (HexCoord → ℤ)) :=
    fun x => hmsosDecodedDecoratedPair x.val
  have hg : Measurable g := hmsosDecodedDecoratedPair_measurable.comp measurable_subtype_coe
  have hEg : MeasurableSet (g ⁻¹' E) := hg hE
  have hgi (v : HexCoord) : hmsosDecoratedPalmTranslate v ⁻¹' (g ⁻¹' E) =ᵐ[
      (hmsosCanonicalRealizationLaw M₀ Q : Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).comap
        ((↑) : HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration))] g ⁻¹' E := by
    filter_upwards [hmsosDecodedDecoratedPair_palm_covariant_ae M₀ Q hvalid L hmarg v] with x hx
    change (g (hmsosDecoratedPalmTranslate v x) ∈ E) = (g x ∈ E)
    dsimp only [g]
    rw [hx]
    exact propext (Set.ext_iff.mp (hinv v) (g x))
  have ht := hmsosDecoratedPalm_event_ergodic M₀ Q hQ L hmarg (g ⁻¹' E) hEg hgi
  rw [hmsosDecodedPhysicalCoupling_decoratedPalm M₀ Q L hmarg hpos]
  rcases ht with ht | ht
  · left
    rw [Measure.smul_apply,Measure.map_apply hg hE,ht,smul_zero]
  · right
    rw [Measure.smul_apply,Measure.map_apply hg hE.compl]
    simpa only [Set.preimage_compl,ht,smul_zero]

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosDecodedDecoratedPair_measurable`

```lean
theorem hmsosDecodedDecoratedPair_measurable: Measurable hmsosDecodedDecoratedPair :=
 hmsosDecodedCommonPair_measurable.comp hmsosEncodeDecoratedMatching_measurable

/-- The raw origin cylinder records exactly the reference's horizontal orientation. -/
theorem hmsosEncodeDecoratedMatching_palm_iff (ω : PlaneHoneycombMatching × HmsosCommonDecoration):
 hmsosEncodeDecoratedMatching ω ∈ physicalPalmCylinder HmsosCommonDecoration ↔
 ω.1.val (blackVertex 0) = 2
```

### `hmsosEncodeDecoratedMatching_palm_iff`

```lean
theorem hmsosEncodeDecoratedMatching_palm_iff (ω : PlaneHoneycombMatching × HmsosCommonDecoration):
 hmsosEncodeDecoratedMatching ω ∈ physicalPalmCylinder HmsosCommonDecoration ↔
 ω.1.val (blackVertex 0) = 2
```

### `hmsosDecoratedPalmSection_eq_rawPalm_ae`

```lean
theorem hmsosDecoratedPalmSection_eq_rawPalm_ae
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation):
 hmsosDecoratedPalmSection =ᵐ[(hmsosCanonicalRealizationLaw M₀ Q: Measure _)]
 hmsosEncodeDecoratedMatching ⁻¹' physicalPalmCylinder HmsosCommonDecoration
```

### `hmsosConditionMeasure_eq`

```lean
theorem hmsosConditionMeasure_eq {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
 (μ : ProbabilityMeasure Ω) (A: Set Ω) (hp: 0 < μ A):
 (conditionProbabilityMeasure μ A: Measure Ω) =
 ((μ : Measure Ω) A)⁻¹ • (μ : Measure Ω).restrict A
```

### `hmsosDecodedPhysicalCoupling_decoratedPalm`

```lean
theorem hmsosDecodedPhysicalCoupling_decoratedPalm
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
 (hpos: 0 < Q (physicalPalmCylinder HmsosCommonDecoration)):
 (hmsosDecodedPhysicalCoupling Q: Measure ((HexCoord → ℤ) × (HexCoord → ℤ))) =
 ((Q: Measure HmsosCommonDiagonalData) (physicalPalmCylinder HmsosCommonDecoration))⁻¹ •
 (((hmsosCanonicalRealizationLaw M₀ Q: Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).comap
 ((↑): HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration))).map
 (fun x => hmsosDecodedDecoratedPair x.val))
```

### `hmsosDecodedDecoratedPair_palm_covariant_ae`

```lean
theorem hmsosDecodedDecoratedPair_palm_covariant_ae
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (hvalid: ∀ᵐ ω ∂(Q: Measure _),HmsosValidPlanarDiagonalData ω)
 (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) (v: HexCoord):
 ∀ᵐ x ∂((hmsosCanonicalRealizationLaw M₀ Q: Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).comap
 ((↑): HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration))),
 hmsosDecodedDecoratedPair (hmsosDecoratedPalmTranslate v x).val =
 hmsosPhysicalPairShift v (hmsosDecodedDecoratedPair x.val)
```

### `hmsosDecodedPhysicalCoupling_ergodic`

```lean
theorem hmsosDecodedPhysicalCoupling_ergodic
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (hQ: HmsosStationaryMixingDiagonalLaw Q)
 (hvalid: ∀ᵐ ω ∂(Q: Measure _), HmsosValidPlanarDiagonalData ω)
 (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
 (hpos: 0 < Q (physicalPalmCylinder HmsosCommonDecoration))
 (E: Set ((HexCoord → ℤ) × (HexCoord → ℤ))) (hE: MeasurableSet E)
 (hinv: ∀ v,hmsosPhysicalPairShift v ⁻¹' E = E):
 (hmsosDecodedPhysicalCoupling Q: Measure _) E = 0 ∨
 (hmsosDecodedPhysicalCoupling Q: Measure _) Eᶜ = 0
```

-/
