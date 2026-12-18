-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitLawSupport
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement

/-! # The actual Palm reference marginal

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]; §6.1 [`sec:quantitative-coordinate-change`]. The conditioning mass is that
of the original raw horizontal-edge cylinder.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Total column magnetization is measurable, including nongraph inputs. -/
theorem hmsosColumnHeight_measurable (z : HexCoord) :
    Measurable (fun σ : Cube → Bool => TiltedIsing.columnHeight σ z) := by
  have hf : Measurable (fun σ : Cube → Bool => fun k : ℤ => σ (z.1,z.2,k)) := by
    apply Measurable.of_eval
    intro k
    exact measurable_pi_apply _
  exact hmsosCharge_measurable.comp hf

/-- No graph cutoff is needed to make the source reference height Borel. -/
theorem hmsosPhysicalPalmReferenceHeight_measurable : Measurable physicalPalmReferenceHeight := by
  apply Measurable.of_eval
  intro z
  have hm : Measurable (matchingSurface : PlaneHoneycombMatching → Cube → Bool) := by
    apply Measurable.of_eval
    intro c
    unfold matchingSurface
    exact (measurable_of_countable (fun h : ℤ => decide (c.2.2 ≤ h))).comp
      (hmsosMatchingHeight_continuous (diagProj c)).measurable
  exact ((hmsosColumnHeight_measurable (z+(1,1))).comp hm).sub measurable_const

/-- The decoded reference is the single Borel realization of the raw matching. -/
theorem hmsosDecodedCommonPair_reference_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure _),HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) :
    ∀ᵐ ω ∂(conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration) : Measure _),
      (hmsosDecodedCommonPair ω).1 =
        physicalPalmReferenceHeight (hmsosRawMatchingRealization M₀ ω.1) := by
  filter_upwards [hmsosDecodedCommonPair_realized_ae M₀ Q hvalid L hmarg hpos] with ω hω
  obtain ⟨M,he,σ,hM,hD,hpair,hwin,hsort⟩ := hω
  rw [hpair,← hM,hmsosRawMatchingRealization_encode]

/-- Exact physical Palm pushforward for the reference marginal of the coupling. -/
theorem hmsosDecodedPhysicalCoupling_referenceLaw
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure _),HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) :
    (hmsosDecodedPhysicalCoupling Q : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight := by
  let r : HmsosCommonDiagonalData → PlaneHoneycombMatching :=
    fun ω => hmsosRawMatchingRealization M₀ ω.1
  have hr : Measurable r := (hmsosRawMatchingRealization_measurable M₀).comp measurable_fst
  let A : Set PlaneHoneycombMatching := {M | M.val (blackVertex 0) = 2}
  have hA : MeasurableSet A := (measurableSet_singleton 2).preimage
    ((measurable_pi_apply (blackVertex 0)).comp measurable_subtype_coe)
  have hrL : (Q : Measure HmsosCommonDiagonalData).map r = L.measure := by
    have hh := hmsosPhysicalLocalLimit_realizedReferenceLaw M₀ Q L hmarg
    rw [Measure.map_map measurable_fst (hmsosDecoratedRealization_measurable M₀)] at hh
    exact hh
  have hroot : r ⁻¹' A =ᵐ[(Q : Measure HmsosCommonDiagonalData)]
      physicalPalmCylinder HmsosCommonDecoration := by
    filter_upwards [hmsosPhysicalLocalLimit_rawReference_realizable_ae Q L hmarg] with ω hω
    obtain ⟨M,hM⟩ := hω
    change (r ω ∈ A) = (ω ∈ physicalPalmCylinder HmsosCommonDecoration)
    apply propext
    change (hmsosRawMatchingRealization M₀ ω.1).val (blackVertex 0) = 2 ↔ _
    rw [← hM,hmsosRawMatchingRealization_encode]
    have hh := (hmsosEncodeDecoratedMatching_palm_iff (M,ω.2)).symm
    simpa only [hmsosEncodeDecoratedMatching,hM,Prod.mk.eta] using hh
  have hmass : L.measure A = (Q : Measure HmsosCommonDiagonalData)
      (physicalPalmCylinder HmsosCommonDecoration) := by
    rw [← hrL,Measure.map_apply hr hA]
    exact measure_congr hroot
  change (((conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration) :
    Measure HmsosCommonDiagonalData).map hmsosDecodedCommonPair).map Prod.fst) = _
  rw [Measure.map_map measurable_fst hmsosDecodedCommonPair_measurable]
  trans (conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration) : Measure _).map
    (physicalPalmReferenceHeight ∘ r)
  · exact Measure.map_congr (hmsosDecodedCommonPair_reference_ae M₀ Q hvalid L hmarg hpos)
  rw [hmsosConditionMeasure_eq Q _ hpos,
    Measure.map_smul _ (hmsosPhysicalPalmReferenceHeight_measurable.comp hr).aemeasurable,
    ← Measure.map_map hmsosPhysicalPalmReferenceHeight_measurable hr,
    ← Measure.restrict_congr_set hroot,
    ← Measure.restrict_map hr hA,hrL]
  change _ = ((L.measure A)⁻¹ • L.measure.restrict A).map physicalPalmReferenceHeight
  rw [Measure.map_smul _ hmsosPhysicalPalmReferenceHeight_measurable.aemeasurable,hmass]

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

### `hmsosColumnHeight_measurable`

```lean
theorem hmsosColumnHeight_measurable (z: HexCoord):
 Measurable (fun σ : Cube → Bool => TiltedIsing.columnHeight σ z)
```

### `hmsosPhysicalPalmReferenceHeight_measurable`

```lean
theorem hmsosPhysicalPalmReferenceHeight_measurable: Measurable physicalPalmReferenceHeight
```

### `hmsosDecodedCommonPair_reference_ae`

```lean
theorem hmsosDecodedCommonPair_reference_ae
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (hvalid: ∀ᵐ ω ∂(Q: Measure _),HmsosValidPlanarDiagonalData ω)
 (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
 (hpos: 0 < Q (physicalPalmCylinder HmsosCommonDecoration)):
 ∀ᵐ ω ∂(conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration): Measure _),
 (hmsosDecodedCommonPair ω).1 =
 physicalPalmReferenceHeight (hmsosRawMatchingRealization M₀ ω.1)
```

### `hmsosDecodedPhysicalCoupling_referenceLaw`

```lean
theorem hmsosDecodedPhysicalCoupling_referenceLaw
 (M₀ : PlaneHoneycombMatching) (Q: ProbabilityMeasure HmsosCommonDiagonalData)
 (hvalid: ∀ᵐ ω ∂(Q: Measure _),HmsosValidPlanarDiagonalData ω)
 (L: StationaryErgodicLozengeLaw)
 (hmarg: Q.map hmsosForgetDecoration =
 (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
 (hpos: 0 < Q (physicalPalmCylinder HmsosCommonDecoration)):
 (hmsosDecodedPhysicalCoupling Q: Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.fst =
 (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight
```

-/
