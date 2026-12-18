-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDecodedCoupling

/-! # Root normalization of the decoded physical coupling

§6.2.3 [`sec:hmsos-rooting`]; Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The physical pair is rooted by
the reference horizontal face, as a conclusion of conditioning on the
actual raw origin cylinder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The raw origin edge tests exactly horizontal orientation in the
matching, with no integrated-height coordinate in the input. -/
theorem hmsosRawMatchingObservation_horizontal
    (M : PlaneHoneycombMatching) (D : HmsosCommonDecoration)
    (h : (hmsosRawMatchingObservation M, D) ∈ physicalPalmCylinder HmsosCommonDecoration) :
    M.val (blackVertex 0) = 2 := by
  have hm : (blackVertex 0, whiteVertex 0) ∈ surfacePlaquetteImage (matchingSurface M) :=
    of_decide_eq_true h
  rw [matchingSurface_image] at hm
  obtain ⟨p, hp⟩ := hm
  have hp0 : p = 0 := congrArg (fun e : HexVertex × HexVertex => e.1.1) hp
  subst p
  have hmate : M.mate (blackVertex 0) = whiteVertex 0 := congrArg Prod.snd hp
  rw [M.orientation_eq_edgeOrientation, hmate]
  simpa [honeycombNeighborCoord] using edgeOrientation_blackNeighbor 0 2

/-- The normalized restriction is supported on its conditioning event. -/
theorem hmsosConditionProbabilityMeasure_mem {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (Q : ProbabilityMeasure Ω) (A : Set Ω) (hA : MeasurableSet A) (hpos : 0 < Q A) :
    ∀ᵐ x ∂(conditionProbabilityMeasure Q A : Measure Ω), x ∈ A := by
  have hn : Q.toFiniteMeasure.restrict A ≠ 0 := by
    rw [FiniteMeasure.restrict_nonzero_iff]
    exact hpos.ne'
  unfold conditionProbabilityMeasure
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hn]
  exact Measure.ae_smul_measure (ae_restrict_mem hA) _

/-- The whole pair constructed from the raw Palm law has reference
height zero at the origin on one probability-one decoding event. -/
theorem hmsosDecodedCommonPair_reference_zero_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) :
    ∀ᵐ ω ∂(conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration) :
      Measure HmsosCommonDiagonalData), (hmsosDecodedCommonPair ω).1 0 = 0 := by
  filter_upwards [hmsosDecodedCommonPair_realized_ae M₀ Q hvalid L hmarg hpos,
    hmsosConditionProbabilityMeasure_mem Q _
      (physicalPalmCylinder_isClopen (Decoration := HmsosCommonDecoration)).2.measurableSet hpos]
    with ω hr hroot
  obtain ⟨M, he, σ, hM, hσ, hp, _⟩ := hr
  have hm : (hmsosRawMatchingObservation M, ω.2) ∈ physicalPalmCylinder HmsosCommonDecoration := by
    simpa only [hM] using hroot
  have hz := physicalPalmReferenceHeight_zero M
    (footprintStack_graph (matchingSurface M) (matchingSurface_monotone M) (he 2))
    (hmsosRawMatchingObservation_horizontal M ω.2 hm)
  simpa only [hp, Prod.zero_eq_mk] using hz

/-- The candidate physical coupling itself has the source's common
reference-root normalization, as an almost-sure property of its height
fields rather than of an auxiliary chosen realization. -/
theorem hmsosDecodedPhysicalCoupling_reference_zero_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) :
    ∀ᵐ p ∂(hmsosDecodedPhysicalCoupling Q : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),
      p.1 0 = 0 := by
  have hm : Measurable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) => p.1 0) :=
    (measurable_pi_apply 0).comp measurable_fst
  have hset : MeasurableSet {p : (HexCoord → ℤ) × (HexCoord → ℤ) | p.1 0 = 0} :=
    hm (measurableSet_singleton (0 : ℤ))
  exact (ae_map_iff hmsosDecodedCommonPair_measurable.aemeasurable hset).mpr
    (hmsosDecodedCommonPair_reference_zero_ae M₀ Q hvalid L hmarg hpos)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These are construction helpers for §6.2.3 [`sec:hmsos-rooting`]; §6.3.2 [`sec:physical-local-limit`]. No physical-local-limit or GFF parent is registered here.

* Complete atoms and their weights are the actual full physical Gibbs
  carriers and partition functions. The section reindexing retains the
  original `q.out` observation and every decoration coordinate.
* Periods, finite windows, patches, and winding sequences have exactly
  the types and quantifier order displayed below. A fixed-patch
  embedding threshold is not a cutoff on the sampled defects.
* Raw support and marginal hypotheses `hvalid`, `hmarg` are explicit
  conclusions to be supplied by the joint and reference statements.
  No independent physical coupling is assumed. `hpos` is the source's
  positive horizontal-face probability.
* Reference comparison `href`, actual fiber monotonicity `hmono`,
  observation faithfulness `ho`, and quotient embedding `hinj`, where
  displayed, remain explicit deterministic comparison conditions.
  In particular this module does not assert faithfulness after a change
  of orbit representative without proving that geometric transport.
* Certificates quantify over every extension of their finite raw input.
  Their realizing matching and compatible family are auxiliary evidence;
  the observed codes still have a countable carrier.
* Each conclusion is exactly the final type below: measurable transport,
  measure equality, clopen cover, pathwise window identity, or normalized
  decoded coupling. Candidate couplings are not asserted to be physical
  local limits or stationary ergodic laws by definition.

### `hmsosRawMatchingObservation_horizontal`

```lean
theorem hmsosRawMatchingObservation_horizontal
    (M : PlaneHoneycombMatching) (D : HmsosCommonDecoration)
    (h : (hmsosRawMatchingObservation M, D) ∈ physicalPalmCylinder HmsosCommonDecoration) :
    M.val (blackVertex 0) = 2
```

### `hmsosConditionProbabilityMeasure_mem`

```lean
theorem hmsosConditionProbabilityMeasure_mem {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (Q : ProbabilityMeasure Ω) (A : Set Ω) (hA : MeasurableSet A) (hpos : 0 < Q A) :
    ∀ᵐ x ∂(conditionProbabilityMeasure Q A : Measure Ω), x ∈ A
```

### `hmsosDecodedCommonPair_reference_zero_ae`

```lean
theorem hmsosDecodedCommonPair_reference_zero_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) :
    ∀ᵐ ω ∂(conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration) :
      Measure HmsosCommonDiagonalData), (hmsosDecodedCommonPair ω).1 0 = 0
```

### `hmsosDecodedPhysicalCoupling_reference_zero_ae`

```lean
theorem hmsosDecodedPhysicalCoupling_reference_zero_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) :
    ∀ᵐ p ∂(hmsosDecodedPhysicalCoupling Q : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))),
      p.1 0 = 0
```
-/
