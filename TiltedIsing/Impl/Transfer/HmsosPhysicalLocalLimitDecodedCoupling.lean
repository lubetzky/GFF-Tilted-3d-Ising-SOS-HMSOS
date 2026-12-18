-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMeasurableDecoder
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDecodedCharge

/-! # One measurable common pair for all physical windows

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Single-site decoders give a Borel map to the entire
pair of height fields. On the actual raw support it agrees with every
finite-window decoder, using one common compatible planar family.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Decode both height fields from the same raw sample. -/
def hmsosDecodedCommonPair (ω : HmsosCommonDiagonalData) :
    (HexCoord → ℤ) × (HexCoord → ℤ) :=
  (fun z => (hmsosCertifiedDecoder {z} ω ⟨z, by simp⟩).1,
    fun z => (hmsosCertifiedDecoder {z} ω ⟨z, by simp⟩).2)

theorem hmsosDecodedCommonPair_measurable : Measurable hmsosDecodedCommonPair := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro z
    exact (measurable_fst.comp (measurable_pi_apply ⟨z, by simp⟩)).comp
      (hmsosCertifiedDecoder_measurable {z})
  · apply measurable_pi_lambda
    intro z
    exact (measurable_snd.comp (measurable_pi_apply ⟨z, by simp⟩)).comp
      (hmsosCertifiedDecoder_measurable {z})

/-- All singleton queries agree with the same canonical realization,
so they reconstruct the entire pair of physical fields. -/
theorem hmsosDecodedCommonPair_canonical
    (M : PlaneHoneycombMatching) (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he))
    (D : HmsosCommonDecoration)
    (hD : ∀ A, D A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A) :
    hmsosDecodedCommonPair (hmsosRawMatchingObservation M, D) =
      (physicalPalmReferenceHeight M,
        hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin (hmsosPalmPlanarReference M he) σ)) := by
  have h (z : HexCoord) := congrFun (hmsosCertifiedDecoder_canonical {z} M he σ D hD)
    ⟨z, by simp⟩
  apply Prod.ext
  · funext z
    exact congrArg Prod.fst (h z)
  · funext z
    exact congrArg Prod.snd (h z)

/-- The whole-field map and every finite-window map are compatible on
all actual canonical planar configurations. -/
theorem hmsosDecodedCommonPair_window
    (M : PlaneHoneycombMatching) (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he))
    (D : HmsosCommonDecoration)
    (hD : ∀ A, D A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A)
    (F : Finset HexCoord) :
    hmsosCertifiedDecoder F (hmsosRawMatchingObservation M, D) =
      fun z : {z : HexCoord // z ∈ F} =>
        ((hmsosDecodedCommonPair (hmsosRawMatchingObservation M, D)).1 z.val,
          (hmsosDecodedCommonPair (hmsosRawMatchingObservation M, D)).2 z.val) := by
  rw [hmsosDecodedCommonPair_canonical M he σ D hD,
    hmsosCertifiedDecoder_canonical F M he σ D hD]
  rfl

/-- A positive-probability conditioning preserves every almost-sure
property. This also applies to nonmeasurable predicates already known
to hold almost surely, via the restriction and scalar measure filters. -/
theorem hmsosConditionProbabilityMeasure_ae {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (Q : ProbabilityMeasure Ω) (A : Set Ω) (hpos : 0 < Q A)
    {P : Ω → Prop} (hP : ∀ᵐ x ∂(Q : Measure Ω), P x) :
    ∀ᵐ x ∂(conditionProbabilityMeasure Q A : Measure Ω), P x := by
  have hn : Q.toFiniteMeasure.restrict A ≠ 0 := by
    rw [FiniteMeasure.restrict_nonzero_iff]
    exact hpos.ne'
  unfold conditionProbabilityMeasure
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hn]
  exact Measure.ae_smul_measure (ae_restrict_of_ae hP) _

/-- Candidate physical joint law obtained from the actual conditioned
raw joint law by the measurable whole-field decoder. Identifying it
as the finite-volume physical local limit is a separate assertion. -/
def hmsosDecodedPhysicalCoupling (Q : ProbabilityMeasure HmsosCommonDiagonalData) :
    ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ)) :=
  (conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration)).map
    hmsosDecodedCommonPair

/-- A single probability-one event identifies the decoded whole pair,
all its finite windows, and its sorting identity with one actual
canonical family. Conditioning at the origin retains this event. -/
theorem hmsosDecodedCommonPair_realized_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) :
    ∀ᵐ ω ∂(conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration) :
        Measure HmsosCommonDiagonalData),
      ∃ (M : PlaneHoneycombMatching)
        (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
        (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he)),
        hmsosRawMatchingObservation M = ω.1 ∧
        (∀ A, ω.2 A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A) ∧
        hmsosDecodedCommonPair ω =
          (physicalPalmReferenceHeight M,
            hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin (hmsosPalmPlanarReference M he) σ)) ∧
        (∀ F : Finset HexCoord, hmsosCertifiedDecoder F ω =
          fun z : {z : HexCoord // z ∈ F} =>
            ((hmsosDecodedCommonPair ω).1 z.val, (hmsosDecodedCommonPair ω).2 z.val)) ∧
        tetris 0 (hmsosDecodedPhysicalSpin (hmsosPalmPlanarReference M he) σ) =
          hmsosReferencePhysicalSpin (hmsosPalmPlanarReference M he) := by
  apply hmsosConditionProbabilityMeasure_ae Q _ hpos
  filter_upwards [hmsosPhysicalLocalLimit_canonicalPatchCover_ae M₀ Q hvalid L hmarg,
    hmsosPhysicalLocalLimit_rawReference_realizable_ae Q L hmarg] with ω hc hr
  obtain ⟨⟨he, σ, hσ⟩, _⟩ := hc
  let M := hmsosRawMatchingRealization M₀ ω.1
  have hM : hmsosRawMatchingObservation M = ω.1 := by
    obtain ⟨N, hN⟩ := hr
    dsimp only [M]
    rw [← hN, hmsosRawMatchingRealization_encode]
  have hω : (hmsosRawMatchingObservation M, ω.2) = ω := Prod.ext hM rfl
  refine ⟨M, he, σ, hM, hσ, ?_, ?_, ?_⟩
  · simpa only [hω] using hmsosDecodedCommonPair_canonical M he σ ω.2 hσ
  · intro F
    simpa only [hω] using hmsosDecodedCommonPair_window M he σ ω.2 hσ F
  · exact (hmsosPhysicalLocalLimit_decodedChargeConservation _ σ).2.2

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

### `hmsosDecodedCommonPair`

```lean
def hmsosDecodedCommonPair (ω : HmsosCommonDiagonalData) :
    (HexCoord → ℤ) × (HexCoord → ℤ)
```

### `hmsosDecodedCommonPair_measurable`

```lean
theorem hmsosDecodedCommonPair_measurable : Measurable hmsosDecodedCommonPair
```

### `hmsosDecodedCommonPair_canonical`

```lean
theorem hmsosDecodedCommonPair_canonical
    (M : PlaneHoneycombMatching) (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he))
    (D : HmsosCommonDecoration)
    (hD : ∀ A, D A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A) :
    hmsosDecodedCommonPair (hmsosRawMatchingObservation M, D) =
      (physicalPalmReferenceHeight M,
        hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin (hmsosPalmPlanarReference M he) σ))
```

### `hmsosDecodedCommonPair_window`

```lean
theorem hmsosDecodedCommonPair_window
    (M : PlaneHoneycombMatching) (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he))
    (D : HmsosCommonDecoration)
    (hD : ∀ A, D A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A)
    (F : Finset HexCoord) :
    hmsosCertifiedDecoder F (hmsosRawMatchingObservation M, D) =
      fun z : {z : HexCoord // z ∈ F} =>
        ((hmsosDecodedCommonPair (hmsosRawMatchingObservation M, D)).1 z.val,
          (hmsosDecodedCommonPair (hmsosRawMatchingObservation M, D)).2 z.val)
```

### `hmsosConditionProbabilityMeasure_ae`

```lean
theorem hmsosConditionProbabilityMeasure_ae {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (Q : ProbabilityMeasure Ω) (A : Set Ω) (hpos : 0 < Q A)
    {P : Ω → Prop} (hP : ∀ᵐ x ∂(Q : Measure Ω), P x) :
    ∀ᵐ x ∂(conditionProbabilityMeasure Q A : Measure Ω), P x
```

### `hmsosDecodedPhysicalCoupling`

```lean
def hmsosDecodedPhysicalCoupling (Q : ProbabilityMeasure HmsosCommonDiagonalData) :
    ProbabilityMeasure ((HexCoord → ℤ) × (HexCoord → ℤ))
```

### `hmsosDecodedCommonPair_realized_ae`

```lean
theorem hmsosDecodedCommonPair_realized_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation)
    (hpos : 0 < Q (physicalPalmCylinder HmsosCommonDecoration)) :
    ∀ᵐ ω ∂(conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration) :
        Measure HmsosCommonDiagonalData),
      ∃ (M : PlaneHoneycombMatching)
        (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
        (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he)),
        hmsosRawMatchingObservation M = ω.1 ∧
        (∀ A, ω.2 A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A) ∧
        hmsosDecodedCommonPair ω =
          (physicalPalmReferenceHeight M,
            hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin (hmsosPalmPlanarReference M he) σ)) ∧
        (∀ F : Finset HexCoord, hmsosCertifiedDecoder F ω =
          fun z : {z : HexCoord // z ∈ F} =>
            ((hmsosDecodedCommonPair ω).1 z.val, (hmsosDecodedCommonPair ω).2 z.val)) ∧
        tetris 0 (hmsosDecodedPhysicalSpin (hmsosPalmPlanarReference M he) σ) =
          hmsosReferencePhysicalSpin (hmsosPalmPlanarReference M he)
```
-/
