-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSpatialFamily

/-! # The same geometric action on realized decorated matchings

§6.3.1 [`sec:hmsos-reconstruction`]; the proof of Lemma 6.15 [`lem:physical-reconstruction`]. This retains the full decoration
while identifying the reference through its proved Borel realization.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Dimers (translatePlaneMatching)
open scoped Classical
noncomputable section

/-- An oriented matching edge is fixed by its black endpoint and mate. -/
theorem hmsosMatchingSurface_edge_iff (M : PlaneHoneycombMatching) (e : HexVertex × HexVertex) :
    e ∈ surfacePlaquetteImage (matchingSurface M) ↔ e.1.2 = true ∧ e.2 = M.mate e.1 := by
  rw [matchingSurface_image]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨hc,he⟩
    have hb : blackVertex e.1.1 = e.1 := Prod.ext rfl hc.symm
    exact ⟨e.1.1,Prod.ext hb ((congrArg (PeriodicHoneycombMatching.mate M) hb).trans he.symm)⟩

/-- The raw reference coordinate transforms by the actual plane matching translation. -/
theorem hmsosRawMatchingObservation_translate (z : HexCoord) (M : PlaneHoneycombMatching) :
    hmsosRawMatchingObservation (translatePlaneMatching (-z) M) =
      fun e => hmsosRawMatchingObservation M (translateHex z e.1,translateHex z e.2) := by
  funext e
  apply Bool.decide_congr
  rw [hmsosMatchingSurface_edge_iff,hmsosMatchingSurface_edge_iff]
  have hm : M.mate (translateHex z e.1) =
      translateHex z ((translatePlaneMatching (-z) M).mate e.1) := by
    simp only [PeriodicHoneycombMatching.mate,translatePlaneMatching,neg_neg,
      lozengeNeighbor_translate]
  rw [hm]
  have hinj : Function.Injective (translateHex z) := by
    intro v w h
    have hp := congrArg Prod.fst h
    have hc := congrArg Prod.snd h
    apply Prod.ext
    · exact add_right_cancel hp
    · exact hc
  exact and_congr Iff.rfl (hinj.eq_iff.symm)

/-- The full raw encoding of a realized decorated matching. -/
def hmsosEncodeDecoratedMatching (ω : PlaneHoneycombMatching × HmsosCommonDecoration) :
    HmsosCommonDiagonalData := (hmsosRawMatchingObservation ω.1,ω.2)

theorem hmsosEncodeDecoratedMatching_measurable : Measurable hmsosEncodeDecoratedMatching :=
  (hmsosRawMatchingObservation_continuous.measurable.comp measurable_fst).prodMk measurable_snd

/-- Translate the matching and every full marked observation together. -/
def hmsosDecoratedMatchingTranslate (z : HexCoord)
    (ω : PlaneHoneycombMatching × HmsosCommonDecoration) : PlaneHoneycombMatching × HmsosCommonDecoration :=
  (translatePlaneMatching (-z) ω.1,(hmsosCommonDiagonalTranslate z (hmsosEncodeDecoratedMatching ω)).2)

/-- The realized action encodes to exactly the raw geometric action. -/
theorem hmsosDecoratedMatchingTranslate_encode (z : HexCoord)
    (ω : PlaneHoneycombMatching × HmsosCommonDecoration) :
    hmsosEncodeDecoratedMatching (hmsosDecoratedMatchingTranslate z ω) =
      hmsosCommonDiagonalTranslate z (hmsosEncodeDecoratedMatching ω) := by
  apply Prod.ext
  · exact hmsosRawMatchingObservation_translate z ω.1
  · rfl

theorem hmsosEncodeDecoratedMatching_injective : Function.Injective hmsosEncodeDecoratedMatching := by
  intro ω η h
  apply Prod.ext
  · exact hmsosRawMatchingObservation_injective (congrArg (fun x : HmsosCommonDiagonalData => x.1) h)
  · exact congrArg (fun x : HmsosCommonDiagonalData => x.2) h

/-- Exact action laws follow from the injective full raw encoding. -/
theorem hmsosDecoratedMatchingTranslate_add (z w : HexCoord)
    (ω : PlaneHoneycombMatching × HmsosCommonDecoration) :
    hmsosDecoratedMatchingTranslate z (hmsosDecoratedMatchingTranslate w ω) =
      hmsosDecoratedMatchingTranslate (z+w) ω := by
  apply hmsosEncodeDecoratedMatching_injective
  rw [hmsosDecoratedMatchingTranslate_encode,hmsosDecoratedMatchingTranslate_encode,
    hmsosDecoratedMatchingTranslate_encode,hmsosCommonDiagonalTranslate_add]

@[simp] theorem hmsosDecoratedMatchingTranslate_zero (ω : PlaneHoneycombMatching × HmsosCommonDecoration) :
    hmsosDecoratedMatchingTranslate 0 ω = ω := by
  apply hmsosEncodeDecoratedMatching_injective
  rw [hmsosDecoratedMatchingTranslate_encode,hmsosCommonDiagonalTranslate_zero]

/-- Decoding a realized raw reference returns the same matching and decoration. -/
theorem hmsosDecoratedRealization_encode (M₀ : PlaneHoneycombMatching)
    (ω : PlaneHoneycombMatching × HmsosCommonDecoration) :
    hmsosDecoratedRealization M₀ (hmsosEncodeDecoratedMatching ω) = ω := by
  apply Prod.ext
  · exact hmsosRawMatchingRealization_encode M₀ ω.1
  · rfl

/-- The geometric action commutes with the fixed Borel realization on
all realizable reference data. -/
theorem hmsosDecoratedRealization_translate (M₀ : PlaneHoneycombMatching) (z : HexCoord)
    (ω : HmsosCommonDiagonalData) (hω : ∃ M : PlaneHoneycombMatching,hmsosRawMatchingObservation M = ω.1) :
    hmsosDecoratedRealization M₀ (hmsosCommonDiagonalTranslate z ω) =
      hmsosDecoratedMatchingTranslate z (hmsosDecoratedRealization M₀ ω) := by
  obtain ⟨M,hM⟩ := hω
  have he : ω = hmsosEncodeDecoratedMatching (M,ω.2) := Prod.ext hM.symm rfl
  rw [he,← hmsosDecoratedMatchingTranslate_encode,hmsosDecoratedRealization_encode,
    hmsosDecoratedRealization_encode]

/-- The realized action is measurable on the entire carrier. -/
theorem hmsosDecoratedMatchingTranslate_measurable (M₀ : PlaneHoneycombMatching) (z : HexCoord) :
    Measurable (hmsosDecoratedMatchingTranslate z) := by
  have he : hmsosDecoratedMatchingTranslate z = hmsosDecoratedRealization M₀ ∘
      hmsosCommonDiagonalTranslate z ∘ hmsosEncodeDecoratedMatching := by
    funext ω
    rw [Function.comp_apply,Function.comp_apply,← hmsosDecoratedMatchingTranslate_encode,
      hmsosDecoratedRealization_encode]
  rw [he]
  exact (hmsosDecoratedRealization_measurable M₀).comp
    ((hmsosCommonDiagonalTranslate_measurable z).comp hmsosEncodeDecoratedMatching_measurable)

/-- Realized geometric translations are measurable bijections. -/
def hmsosDecoratedMatchingTranslateEquiv (M₀ : PlaneHoneycombMatching) (z : HexCoord) :
    (PlaneHoneycombMatching × HmsosCommonDecoration) ≃ᵐ (PlaneHoneycombMatching × HmsosCommonDecoration) where
  toFun := hmsosDecoratedMatchingTranslate z
  invFun := hmsosDecoratedMatchingTranslate (-z)
  left_inv ω := by rw [hmsosDecoratedMatchingTranslate_add,neg_add_cancel,hmsosDecoratedMatchingTranslate_zero]
  right_inv ω := by rw [hmsosDecoratedMatchingTranslate_add,add_neg_cancel,hmsosDecoratedMatchingTranslate_zero]
  measurable_toFun := hmsosDecoratedMatchingTranslate_measurable M₀ z
  measurable_invFun := hmsosDecoratedMatchingTranslate_measurable M₀ (-z)

/-- The realized law retains actual diagonal stationarity. -/
theorem hmsosDecoratedMatchingTranslate_measurePreserving
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : HmsosStationaryMixingDiagonalLaw Q) (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) (z : HexCoord) :
    MeasurePreserving (hmsosDecoratedMatchingTranslate z)
      (hmsosCanonicalRealizationLaw M₀ Q : Measure _) (hmsosCanonicalRealizationLaw M₀ Q : Measure _) := by
  have hf := hmsosDecoratedRealization_measurable M₀
  have ht := hmsosDecoratedMatchingTranslate_measurable M₀ z
  have he : (hmsosDecoratedMatchingTranslate z ∘ hmsosDecoratedRealization M₀) =ᵐ[(Q : Measure _)]
      hmsosDecoratedRealization M₀ ∘ hmsosCommonDiagonalTranslate z := by
    filter_upwards [hmsosPhysicalLocalLimit_rawReference_realizable_ae Q L hmarg] with ω hω
    exact (hmsosDecoratedRealization_translate M₀ z ω hω).symm
  refine ⟨ht,?_⟩
  change ((Q : Measure HmsosCommonDiagonalData).map (hmsosDecoratedRealization M₀)).map _ =
    (Q : Measure HmsosCommonDiagonalData).map (hmsosDecoratedRealization M₀)
  rw [Measure.map_map ht hf,Measure.map_congr he,
    ← Measure.map_map hf (hmsosCommonDiagonalTranslate_measurable z),
    (hmsosCommonDiagonalTranslate_measurePreserving Q hQ z).map_eq]

/-- The exact joint statement supplies ergodicity on the realized decorated
carrier, retaining all reference/mark correlations. -/
def hmsosDecoratedMatchingErgodicAction
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : HmsosStationaryMixingDiagonalLaw Q) (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    TiltedIsing.Impl.ErgodicCorrectionFieldAction (PlaneHoneycombMatching × HmsosCommonDecoration)
      (hmsosCanonicalRealizationLaw M₀ Q : Measure _) where
  shift := hmsosDecoratedMatchingTranslateEquiv M₀
  shift_zero := by
    apply MeasurableEquiv.ext
    funext ω
    exact hmsosDecoratedMatchingTranslate_zero ω
  shift_add z w := by
    apply MeasurableEquiv.ext
    funext ω
    exact (hmsosDecoratedMatchingTranslate_add z w ω).symm
  measurePreserving := hmsosDecoratedMatchingTranslate_measurePreserving M₀ Q hQ L hmarg
  ergodic E hE h1 h2 := by
    let f := hmsosDecoratedRealization M₀
    have hf := hmsosDecoratedRealization_measurable M₀
    have ht := hmsosDecoratedMatchingTranslate_measurable M₀ (1,0)
    have hset : MeasurableSet {x : PlaneHoneycombMatching × HmsosCommonDecoration |
        hmsosDecoratedMatchingTranslate (1,0) x ∈ E ↔ x ∈ E} := by measurability
    have hinv : ∀ᵐ x ∂(hmsosCanonicalRealizationLaw M₀ Q : Measure _),
        hmsosDecoratedMatchingTranslate (1,0) x ∈ E ↔ x ∈ E := by
      filter_upwards [h1] with x hx
      exact Iff.of_eq hx
    have hpull := (ae_map_iff hf.aemeasurable hset).mp hinv
    have hraw : hmsosCommonDiagonalTranslate (1,0) ⁻¹' (f ⁻¹' E) =ᵐ[(Q : Measure _)] f ⁻¹' E := by
      filter_upwards [hpull,hmsosPhysicalLocalLimit_rawReference_realizable_ae Q L hmarg] with ω hi hr
      have hc := hmsosDecoratedRealization_translate M₀ (1,0) ω hr
      change (f (hmsosCommonDiagonalTranslate (1,0) ω) ∈ E) = (f ω ∈ E)
      dsimp only [f]
      rw [hc]
      exact propext hi
    have hh := hmsosCommonDiagonalTranslate_ergodic Q hQ (f ⁻¹' E) (hf hE) hraw
    rcases hh with hh | hh
    · left
      change ((Q : Measure _).map f) E = 0
      rw [Measure.map_apply hf hE]
      exact hh
    · right
      change ((Q : Measure _).map f) Eᶜ = 0
      rw [Measure.map_apply hf hE.compl]
      exact hh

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

### `hmsosMatchingSurface_edge_iff`

```lean
theorem hmsosMatchingSurface_edge_iff (M: PlaneHoneycombMatching) (e: HexVertex × HexVertex):
 e ∈ surfacePlaquetteImage (matchingSurface M) ↔ e.1.2 = true ∧ e.2 = M.mate e.1
```

### `hmsosRawMatchingObservation_translate`

```lean
theorem hmsosRawMatchingObservation_translate (z: HexCoord) (M: PlaneHoneycombMatching):
 hmsosRawMatchingObservation (translatePlaneMatching (-z) M) =
 fun e => hmsosRawMatchingObservation M (translateHex z e.1,translateHex z e.2)
```

### `hmsosEncodeDecoratedMatching_measurable`

```lean
theorem hmsosEncodeDecoratedMatching_measurable: Measurable hmsosEncodeDecoratedMatching :=
 (hmsosRawMatchingObservation_continuous.measurable.comp measurable_fst).prodMk measurable_snd

/-- Translate the matching and every full marked observation together. -/
def hmsosDecoratedMatchingTranslate (z: HexCoord)
 (ω : PlaneHoneycombMatching × HmsosCommonDecoration): PlaneHoneycombMatching × HmsosCommonDecoration :=
 (translatePlaneMatching (-z) ω.1,(hmsosCommonDiagonalTranslate z (hmsosEncodeDecoratedMatching ω)).2)

/-- The realized action encodes to exactly the raw geometric action. -/
theorem hmsosDecoratedMatchingTranslate_encode (z: HexCoord)
 (ω : PlaneHoneycombMatching × HmsosCommonDecoration):
 hmsosEncodeDecoratedMatching (hmsosDecoratedMatchingTranslate z ω) =
 hmsosCommonDiagonalTranslate z (hmsosEncodeDecoratedMatching ω)
```

### `hmsosDecoratedMatchingTranslate_encode`

```lean
theorem hmsosDecoratedMatchingTranslate_encode (z: HexCoord)
 (ω : PlaneHoneycombMatching × HmsosCommonDecoration):
 hmsosEncodeDecoratedMatching (hmsosDecoratedMatchingTranslate z ω) =
 hmsosCommonDiagonalTranslate z (hmsosEncodeDecoratedMatching ω)
```

### `hmsosEncodeDecoratedMatching_injective`

```lean
theorem hmsosEncodeDecoratedMatching_injective: Function.Injective hmsosEncodeDecoratedMatching
```

### `hmsosDecoratedMatchingTranslate_add`

```lean
theorem hmsosDecoratedMatchingTranslate_add (z w: HexCoord)
 (ω : PlaneHoneycombMatching × HmsosCommonDecoration):
 hmsosDecoratedMatchingTranslate z (hmsosDecoratedMatchingTranslate w ω) =
 hmsosDecoratedMatchingTranslate (z+w) ω
```

### `hmsosDecoratedRealization_encode`

```lean
theorem hmsosDecoratedRealization_encode (M₀ : PlaneHoneycombMatching)
 (ω : PlaneHoneycombMatching × HmsosCommonDecoration):
 hmsosDecoratedRealization M₀ (hmsosEncodeDecoratedMatching ω) = ω
```

### `hmsosDecoratedRealization_translate`

```lean
theorem hmsosDecoratedRealization_translate (M₀ : PlaneHoneycombMatching) (z: HexCoord)
 (ω : HmsosCommonDiagonalData) (hω : ∃ M: PlaneHoneycombMatching,hmsosRawMatchingObservation M = ω.1):
 hmsosDecoratedRealization M₀ (hmsosCommonDiagonalTranslate z ω) =
 hmsosDecoratedMatchingTranslate z (hmsosDecoratedRealization M₀ ω)
```

### `hmsosDecoratedMatchingTranslate_measurable`

```lean
theorem hmsosDecoratedMatchingTranslate_measurable (M₀ : PlaneHoneycombMatching) (z: HexCoord):
 Measurable (hmsosDecoratedMatchingTranslate z)
```

### `hmsosDecoratedMatchingTranslate_measurePreserving`

```lean
theorem hmsosDecoratedMatchingTranslate_measurePreserving
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (hQ: HmsosStationaryMixingDiagonalLaw Q) (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) (z: HexCoord):
 MeasurePreserving (hmsosDecoratedMatchingTranslate z)
 (hmsosCanonicalRealizationLaw M₀ Q: Measure _) (hmsosCanonicalRealizationLaw M₀ Q: Measure _)
```

-/
