-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMatchingAction

/-! # The physical Palm action retaining all marks

See the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The proper reference-face anchor
acts on the entire decorated sample, with the same integer lattice shift.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers (translatePlaneMatching)
open scoped Classical
noncomputable section

/-- The actual proper horizontal-face section of complete decorated data. -/
def hmsosDecoratedPalmSection : Set (PlaneHoneycombMatching × HmsosCommonDecoration) :=
  Prod.fst ⁻¹' physicalPalmSection

abbrev HmsosDecoratedPalmSample := {ω : PlaneHoneycombMatching × HmsosCommonDecoration //
  ω ∈ hmsosDecoratedPalmSection}

theorem hmsosDecoratedPalmSection_measurable : MeasurableSet hmsosDecoratedPalmSection :=
  physicalPalmSection_measurable.preimage measurable_fst

/-- The source's unique horizontal reference-face anchor. -/
def hmsosDecoratedPalmAnchor (v : HexCoord) (x : HmsosDecoratedPalmSample) : HexCoord :=
  physicalHorizontalAnchor x.val.1 (v+(1,1))

/-- The reference of a complete anchored translation is the actual
physical matching rerooting. -/
theorem hmsosDecoratedPalmAnchor_matching (v : HexCoord) (x : HmsosDecoratedPalmSample) :
    (hmsosDecoratedMatchingTranslate (hmsosDecoratedPalmAnchor v x) x.val).1 =
      physicalRerootMatching x.val.1 v := by
  change translatePlaneMatching (-(physicalHorizontalAnchor x.val.1 (v+(1,1)))) x.val.1 = _
  rw [physicalRerootMatching,physicalHorizontalAnchor_root x.val.1 x.property.1 x.property.2]
  simp

/-- Translate the whole decorated sample to its physical face anchor. -/
def hmsosDecoratedPalmTranslate (v : HexCoord) (x : HmsosDecoratedPalmSample) : HmsosDecoratedPalmSample :=
  ⟨hmsosDecoratedMatchingTranslate (hmsosDecoratedPalmAnchor v x) x.val,by
    change (hmsosDecoratedMatchingTranslate (hmsosDecoratedPalmAnchor v x) x.val).1 ∈ physicalPalmSection
    rw [hmsosDecoratedPalmAnchor_matching]
    exact physicalPalmSection_reroot_stable x.val.1 x.property v⟩

@[simp] theorem hmsosDecoratedPalmTranslate_zero (x : HmsosDecoratedPalmSample) :
    hmsosDecoratedPalmTranslate 0 x = x := by
  apply Subtype.ext
  change hmsosDecoratedMatchingTranslate (physicalHorizontalAnchor x.val.1 (0+(1,1))) x.val = x.val
  rw [zero_add,physicalHorizontalAnchor_root x.val.1 x.property.1 x.property.2,
    hmsosDecoratedMatchingTranslate_zero]

/-- The same anchor cocycle shifts all reference and mark coordinates. -/
theorem hmsosDecoratedPalmTranslate_add (v w : HexCoord) (x : HmsosDecoratedPalmSample) :
    hmsosDecoratedPalmTranslate v (hmsosDecoratedPalmTranslate w x) =
      hmsosDecoratedPalmTranslate (v+w) x := by
  apply Subtype.ext
  change hmsosDecoratedMatchingTranslate
      (hmsosDecoratedPalmAnchor v (hmsosDecoratedPalmTranslate w x))
      (hmsosDecoratedMatchingTranslate (hmsosDecoratedPalmAnchor w x) x.val) = _
  rw [hmsosDecoratedMatchingTranslate_add]
  have ha : hmsosDecoratedPalmAnchor v (hmsosDecoratedPalmTranslate w x) =
      hmsosDecoratedPalmAnchor (v+w) x-hmsosDecoratedPalmAnchor w x := by
    change physicalHorizontalAnchor
      (hmsosDecoratedMatchingTranslate (hmsosDecoratedPalmAnchor w x) x.val).1 (v+(1,1)) = _
    rw [hmsosDecoratedPalmAnchor_matching,physicalHorizontalAnchor_reroot x.val.1 w v
      x.property.1 x.property.2]
    rfl
  rw [ha,sub_add_cancel]
  rfl

/-- The anchor is measurable on the actual proper section. -/
theorem hmsosDecoratedPalmAnchor_measurable (v : HexCoord) : Measurable (hmsosDecoratedPalmAnchor v) := by
  let f : HmsosDecoratedPalmSample → {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ physicalPalmSection} :=
    fun x => ⟨x.val.1,x.property⟩
  have hf0 : Measurable (fun x : HmsosDecoratedPalmSample => x.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have hf : Measurable f := hf0.subtype_mk
  have ha := measurable_physicalHorizontalAnchor_on_graph_section physicalPalmSection
    (fun (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) (h : M ∈ physicalPalmSection) => h.1) (v+(1,1))
  change Measurable ((fun x : {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching // M ∈ physicalPalmSection} =>
    physicalHorizontalAnchor x.val (v+(1,1))) ∘ f)
  exact ha.comp hf

/-- The complete physical action is measurable, including its variable anchor. -/
theorem hmsosDecoratedPalmTranslate_measurable (M₀ : PlaneHoneycombMatching) (v : HexCoord) :
    Measurable (hmsosDecoratedPalmTranslate v) := by
  have ht : Measurable (fun p : HexCoord × (PlaneHoneycombMatching × HmsosCommonDecoration) =>
      hmsosDecoratedMatchingTranslate p.1 p.2) :=
    measurable_from_prod_countable_right (fun k => hmsosDecoratedMatchingTranslate_measurable M₀ k)
  exact (ht.comp ((hmsosDecoratedPalmAnchor_measurable v).prodMk measurable_subtype_coe)).subtype_mk

/-- Physical rerooting is a measurable group action on the whole section. -/
def hmsosDecoratedPalmEquiv (M₀ : PlaneHoneycombMatching) (v : HexCoord) :
    HmsosDecoratedPalmSample ≃ᵐ HmsosDecoratedPalmSample where
  toFun := hmsosDecoratedPalmTranslate v
  invFun := hmsosDecoratedPalmTranslate (-v)
  left_inv x := by rw [hmsosDecoratedPalmTranslate_add,neg_add_cancel,hmsosDecoratedPalmTranslate_zero]
  right_inv x := by rw [hmsosDecoratedPalmTranslate_add,add_neg_cancel,hmsosDecoratedPalmTranslate_zero]
  measurable_toFun := hmsosDecoratedPalmTranslate_measurable M₀ v
  measurable_invFun := hmsosDecoratedPalmTranslate_measurable M₀ (-v)

/-- The decorated physical and diagonal actions have precisely the same
orbits on the proper horizontal-face section. Marks are never forgotten. -/
theorem hmsosDecoratedPalm_orbits (x y : HmsosDecoratedPalmSample) :
    (∃ k : HexCoord,hmsosDecoratedMatchingTranslate k x.val = y.val) ↔
      ∃ v : HexCoord,hmsosDecoratedPalmTranslate v x = y := by
  constructor
  · rintro ⟨k,hk⟩
    have hm : translatePlaneMatching (-k) x.val.1 = y.val.1 :=
      congrArg Prod.fst hk
    have hroot : x.val.1.val (blackVertex k) = 2 := by
      have hh := y.property.2
      rw [← hm] at hh
      simpa [translatePlaneMatching,translateHex,blackVertex] using hh
    obtain ⟨z,hz⟩ := physicalHorizontalAnchor_surjective x.val.1 x.property.1 k hroot
    refine ⟨z-(1,1),?_⟩
    apply Subtype.ext
    change hmsosDecoratedMatchingTranslate (physicalHorizontalAnchor x.val.1 (z-(1,1)+(1,1))) x.val = y.val
    rw [sub_add_cancel,hz]
    exact hk
  · rintro ⟨v,hv⟩
    exact ⟨hmsosDecoratedPalmAnchor v x,congrArg Subtype.val hv⟩

/-- The generic reconstruction ergodicity theorem now applies to the
complete decorated Palm action, with its orbit premise proved internally. -/
theorem hmsosDecoratedPalm_event_ergodic
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : HmsosStationaryMixingDiagonalLaw Q) (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (E : Set HmsosDecoratedPalmSample) (hE : MeasurableSet E)
    (hinv : ∀ v,(hmsosDecoratedPalmTranslate v ⁻¹' E) =ᵐ[
      (hmsosCanonicalRealizationLaw M₀ Q : Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).comap
        ((↑) : HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration))] E) :
    (hmsosCanonicalRealizationLaw M₀ Q : Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).comap
        ((↑) : HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration)) E = 0 ∨
      (hmsosCanonicalRealizationLaw M₀ Q : Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).comap
        ((↑) : HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration)) Eᶜ = 0 := by
  apply physical_reconstruction_palm_section_ergodic
    (hmsosDecoratedMatchingErgodicAction M₀ Q hQ L hmarg)
    hmsosDecoratedPalmSection hmsosDecoratedPalmSection_measurable (hmsosDecoratedPalmEquiv M₀)
    (by apply MeasurableEquiv.ext; funext x; exact hmsosDecoratedPalmTranslate_zero x)
    (by intro v w; apply MeasurableEquiv.ext; funext x; exact (hmsosDecoratedPalmTranslate_add v w x).symm)
    E hE hinv
  exact hmsosDecoratedPalm_orbits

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

### `hmsosDecoratedPalmSection_measurable`

```lean
theorem hmsosDecoratedPalmSection_measurable: MeasurableSet hmsosDecoratedPalmSection :=
 physicalPalmSection_measurable.preimage measurable_fst

/-- The source's unique horizontal reference-face anchor. -/
def hmsosDecoratedPalmAnchor (v: HexCoord) (x: HmsosDecoratedPalmSample): HexCoord :=
 physicalHorizontalAnchor x.val.1 (v+(1,1))

/-- The reference of a complete anchored translation is the actual
physical matching rerooting. -/
theorem hmsosDecoratedPalmAnchor_matching (v: HexCoord) (x: HmsosDecoratedPalmSample):
 (hmsosDecoratedMatchingTranslate (hmsosDecoratedPalmAnchor v x) x.val).1 =
 physicalRerootMatching x.val.1 v
```

### `hmsosDecoratedPalmAnchor_matching`

```lean
theorem hmsosDecoratedPalmAnchor_matching (v: HexCoord) (x: HmsosDecoratedPalmSample):
 (hmsosDecoratedMatchingTranslate (hmsosDecoratedPalmAnchor v x) x.val).1 =
 physicalRerootMatching x.val.1 v
```

### `hmsosDecoratedPalmTranslate_add`

```lean
theorem hmsosDecoratedPalmTranslate_add (v w: HexCoord) (x: HmsosDecoratedPalmSample):
 hmsosDecoratedPalmTranslate v (hmsosDecoratedPalmTranslate w x) =
 hmsosDecoratedPalmTranslate (v+w) x
```

### `hmsosDecoratedPalmAnchor_measurable`

```lean
theorem hmsosDecoratedPalmAnchor_measurable (v: HexCoord): Measurable (hmsosDecoratedPalmAnchor v)
```

### `hmsosDecoratedPalmTranslate_measurable`

```lean
theorem hmsosDecoratedPalmTranslate_measurable (M₀ : PlaneHoneycombMatching) (v: HexCoord):
 Measurable (hmsosDecoratedPalmTranslate v)
```

### `hmsosDecoratedPalm_orbits`

```lean
theorem hmsosDecoratedPalm_orbits (x y: HmsosDecoratedPalmSample):
 (∃ k: HexCoord,hmsosDecoratedMatchingTranslate k x.val = y.val) ↔
 ∃ v: HexCoord,hmsosDecoratedPalmTranslate v x = y
```

### `hmsosDecoratedPalm_event_ergodic`

```lean
theorem hmsosDecoratedPalm_event_ergodic
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (hQ: HmsosStationaryMixingDiagonalLaw Q) (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
 (E: Set HmsosDecoratedPalmSample) (hE: MeasurableSet E)
 (hinv: ∀ v,(hmsosDecoratedPalmTranslate v ⁻¹' E) =ᵐ[
 (hmsosCanonicalRealizationLaw M₀ Q: Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).comap
 ((↑): HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration))] E):
 (hmsosCanonicalRealizationLaw M₀ Q: Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).comap
 ((↑): HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration)) E = 0 ∨
 (hmsosCanonicalRealizationLaw M₀ Q: Measure (PlaneHoneycombMatching × HmsosCommonDecoration)).comap
 ((↑): HmsosDecoratedPalmSample → (PlaneHoneycombMatching × HmsosCommonDecoration)) Eᶜ = 0
```

-/
