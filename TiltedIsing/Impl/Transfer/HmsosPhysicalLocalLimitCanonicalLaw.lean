-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCanonicalRealization

/-! # One Borel realization of the joint law and its Palm patch cover

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The exact reference marginal transfers properness to
the one selected matching. The raw carrier's actual planar realizations
are shifted simultaneously onto that matching's canonical Palm lift.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The one Borel realization of the raw decorated joint law. -/
def hmsosCanonicalRealizationLaw (M₀ : PlaneHoneycombMatching)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData) :
    ProbabilityMeasure (PlaneHoneycombMatching × HmsosCommonDecoration) :=
  Q.map (hmsosDecoratedRealization M₀)

/-- The realized law is a genuine representation of the whole
joint law, retaining every correlation between reference and marks. -/
theorem hmsosCanonicalRealizationLaw_encode
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    (hmsosCanonicalRealizationLaw M₀ Q).map
      (fun ω => (hmsosRawMatchingObservation ω.1, ω.2)) = Q := by
  apply Subtype.ext
  exact hmsosPhysicalLocalLimit_rawRealizationLaw M₀ Q L hmarg

/-- Realization of a whole decoration over the canonical reference, with
one coordinate-end proof and one full compatible family for all windows. -/
def HmsosCanonicalPlanarData (M : PlaneHoneycombMatching) (D : HmsosCommonDecoration) : Prop :=
  ∃ he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M),
    ∃ σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he),
      ∀ A, D A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A

/-- The canonical realization and its complete compatible family exist
on one probability-one event, simultaneously for all windows. The
countable clopen marked-patch cover therefore applies to the raw joint
law itself after its single Borel realization. -/
theorem hmsosPhysicalLocalLimit_canonicalPatchCover_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData),
      HmsosCanonicalPlanarData (hmsosRawMatchingRealization M₀ ω.1) ω.2 ∧
        ∀ F : Finset HexCoord, ∃ p : HmsosPalmMarkedPatch F,
          hmsosDecoratedRealization M₀ ω ∈ hmsosPalmMarkedPatchCylinder p.val := by
  have hproper : ∀ᵐ M ∂(((Q : Measure HmsosCommonDiagonalData).map
        (hmsosDecoratedRealization M₀)).map Prod.fst),
      ∃ he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M),
        ∀ (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he))
          (F : Finset HexCoord),
          ∃ p : HmsosPalmMarkedPatch F, HmsosRealizesPalmMarkedPatch p.val M he σ := by
    rw [hmsosPhysicalLocalLimit_realizedReferenceLaw M₀ Q L hmarg]
    exact hmsosPhysicalLocalLimit_palmMarkedPatchCover_ae L
  have hproper' := ae_of_ae_map (hmsosDecoratedRealization_measurable M₀).aemeasurable
    (ae_of_ae_map measurable_fst.aemeasurable hproper)
  filter_upwards [hvalid, hproper',
    hmsosPhysicalLocalLimit_rawReference_realizable_ae Q L hmarg] with ω hω hp hrange
  obtain ⟨he, hcover⟩ := hp
  have hM : hmsosRawMatchingObservation (hmsosRawMatchingRealization M₀ ω.1) = ω.1 := by
    obtain ⟨M, hM⟩ := hrange
    rw [← hM, hmsosRawMatchingRealization_encode]
  obtain ⟨σ, hσ⟩ := hmsosPhysicalLocalLimit_canonicalRealization ω hω
    (hmsosRawMatchingRealization M₀ ω.1) hM he
  refine ⟨⟨he, σ, hσ⟩, ?_⟩
  intro F
  obtain ⟨p, hp⟩ := hcover σ F
  refine ⟨p, hp.1, ?_⟩
  change ω.2 p.val.2.1 = .inl p.val.2.2
  rw [hσ p.val.2.1]
  exact congrArg Sum.inl hp.2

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

### `hmsosCanonicalRealizationLaw_encode`

```lean
theorem hmsosCanonicalRealizationLaw_encode
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    (hmsosCanonicalRealizationLaw M₀ Q).map
      (fun ω => (hmsosRawMatchingObservation ω.1, ω.2)) = Q
```

### `hmsosPhysicalLocalLimit_canonicalPatchCover_ae`

```lean
theorem hmsosPhysicalLocalLimit_canonicalPatchCover_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData),
      HmsosCanonicalPlanarData (hmsosRawMatchingRealization M₀ ω.1) ω.2 ∧
        ∀ F : Finset HexCoord, ∃ p : HmsosPalmMarkedPatch F,
          hmsosDecoratedRealization M₀ ω ∈ hmsosPalmMarkedPatchCylinder p.val
```
-/
