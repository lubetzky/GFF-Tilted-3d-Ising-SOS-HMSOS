-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCanonicalLaw

/-! # Ambient raw clopen cylinders for the Palm marked decoder

See the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Clopen matching cylinders extend
to the ambient compact zero-dimensional edge-indicator carrier. This
provides actual clopen cylinders on the joint statement's carrier, rather
than merely measurable inverse images under the Borel realization.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A matching clopen has an ambient raw clopen extension, agreeing on
every actual matching. Closedness of the matching embedding is essential
here; no arbitrary inverse map is asserted to be continuous. -/
theorem hmsosMatchingClopen_rawExtension (C : Set PlaneHoneycombMatching) (hC : IsClopen C) :
    ∃ V : Set HmsosRawReference, IsClopen V ∧
      ∀ M, hmsosRawMatchingObservation M ∈ V ↔ M ∈ C := by
  let f := hmsosRawMatchingObservation
  have hf := hmsosRawMatchingObservation_isClosedEmbedding
  have hclosed : IsClosed (f '' C) := hf.isClosedMap C hC.1
  have hclosed' : IsClosed (f '' Cᶜ) := hf.isClosedMap Cᶜ hC.compl.1
  have hsub : f '' C ⊆ (f '' Cᶜ)ᶜ := by
    rintro _ ⟨M, hM, rfl⟩ ⟨N, hN, he⟩
    have hNM := hf.injective he
    subst N
    exact hN hM
  obtain ⟨V, hV, hCV, hVC⟩ := exists_clopen_of_closed_subset_open hclosed hclosed'.isOpen_compl hsub
  refine ⟨V, hV, ?_⟩
  intro M
  constructor
  · intro hM
    by_contra hn
    exact hVC hM ⟨M, hn, rfl⟩
  · intro hM
    exact hCV ⟨M, hM, rfl⟩

/-- One ambient raw clopen for each finite orientation patch. Since the
patch carrier is countable, these form one countable observation system. -/
def hmsosRawReferencePatchCylinder (p : HmsosRawMatchingPatch) : Set HmsosRawReference :=
  (hmsosMatchingClopen_rawExtension _ (hmsosRawMatchingPatchCylinder_isClopen p)).choose

theorem hmsosRawReferencePatchCylinder_isClopen (p : HmsosRawMatchingPatch) :
    IsClopen (hmsosRawReferencePatchCylinder p) :=
  (hmsosMatchingClopen_rawExtension _ (hmsosRawMatchingPatchCylinder_isClopen p)).choose_spec.1

theorem hmsosRawReferencePatchCylinder_matching (p : HmsosRawMatchingPatch)
    (M : PlaneHoneycombMatching) :
    hmsosRawMatchingObservation M ∈ hmsosRawReferencePatchCylinder p ↔
      M ∈ hmsosRawMatchingPatchCylinder p :=
  (hmsosMatchingClopen_rawExtension _ (hmsosRawMatchingPatchCylinder_isClopen p)).choose_spec.2 M

/-- The exact ambient clopen input cylinder of a marked Palm patch. -/
def hmsosRawPalmMarkedPatchCylinder (p : HmsosPalmMarkedPatchCode) :
    Set HmsosCommonDiagonalData :=
  {ω | ω.1 ∈ hmsosRawReferencePatchCylinder p.1 ∧ ω.2 p.2.1 = .inl p.2.2}

theorem hmsosRawPalmMarkedPatchCylinder_isClopen (p : HmsosPalmMarkedPatchCode) :
    IsClopen (hmsosRawPalmMarkedPatchCylinder p) := by
  exact ((hmsosRawReferencePatchCylinder_isClopen p.1).preimage continuous_fst).inter
    ((hmsosCommonMarkedList_singleton_isClopen (.inl p.2.2)).preimage
      ((continuous_apply p.2.1).comp continuous_snd))

/-- Every matching realization has exactly the original patch inputs in
the raw extension; the complete mark observation is untouched. -/
theorem hmsosRawPalmMarkedPatchCylinder_matching (p : HmsosPalmMarkedPatchCode)
    (M : PlaneHoneycombMatching) (D : HmsosCommonDecoration) :
    (hmsosRawMatchingObservation M, D) ∈ hmsosRawPalmMarkedPatchCylinder p ↔
      (M, D) ∈ hmsosPalmMarkedPatchCylinder p := by
  exact and_congr (hmsosRawReferencePatchCylinder_matching p.1 M) Iff.rfl

/-- Actual countable ambient CLOPEN cover under the raw joint law. The
canonical normalization and simultaneous family shift were proved
before invoking the matching-carrier cover. -/
theorem hmsosPhysicalLocalLimit_rawMarkedPatchCover_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∀ F : Finset HexCoord,
      ∃ p : HmsosPalmMarkedPatch F, ω ∈ hmsosRawPalmMarkedPatchCylinder p.val := by
  filter_upwards [hmsosPhysicalLocalLimit_canonicalPatchCover_ae M₀ Q hvalid L hmarg,
    hmsosPhysicalLocalLimit_rawReference_realizable_ae Q L hmarg] with ω hcover hrange
  obtain ⟨⟨he, σ, hσ⟩, hF⟩ := hcover
  have hM : hmsosRawMatchingObservation (hmsosRawMatchingRealization M₀ ω.1) = ω.1 := by
    obtain ⟨M, hM⟩ := hrange
    rw [← hM, hmsosRawMatchingRealization_encode]
  intro F
  obtain ⟨p, hp⟩ := hF F
  refine ⟨p, ?_⟩
  have h := (hmsosRawPalmMarkedPatchCylinder_matching p.val
    (hmsosRawMatchingRealization M₀ ω.1) ω.2).mpr hp
  simpa only [hM] using h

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

### `hmsosMatchingClopen_rawExtension`

```lean
theorem hmsosMatchingClopen_rawExtension (C : Set PlaneHoneycombMatching) (hC : IsClopen C) :
    ∃ V : Set HmsosRawReference, IsClopen V ∧
      ∀ M, hmsosRawMatchingObservation M ∈ V ↔ M ∈ C
```

### `hmsosRawReferencePatchCylinder_isClopen`

```lean
theorem hmsosRawReferencePatchCylinder_isClopen (p : HmsosRawMatchingPatch) :
    IsClopen (hmsosRawReferencePatchCylinder p)
```

### `hmsosRawReferencePatchCylinder_matching`

```lean
theorem hmsosRawReferencePatchCylinder_matching (p : HmsosRawMatchingPatch)
    (M : PlaneHoneycombMatching) :
    hmsosRawMatchingObservation M ∈ hmsosRawReferencePatchCylinder p ↔
      M ∈ hmsosRawMatchingPatchCylinder p
```

### `hmsosRawPalmMarkedPatchCylinder_isClopen`

```lean
theorem hmsosRawPalmMarkedPatchCylinder_isClopen (p : HmsosPalmMarkedPatchCode) :
    IsClopen (hmsosRawPalmMarkedPatchCylinder p)
```

### `hmsosRawPalmMarkedPatchCylinder_matching`

```lean
theorem hmsosRawPalmMarkedPatchCylinder_matching (p : HmsosPalmMarkedPatchCode)
    (M : PlaneHoneycombMatching) (D : HmsosCommonDecoration) :
    (hmsosRawMatchingObservation M, D) ∈ hmsosRawPalmMarkedPatchCylinder p ↔
      (M, D) ∈ hmsosPalmMarkedPatchCylinder p
```

### `hmsosPhysicalLocalLimit_rawMarkedPatchCover_ae`

```lean
theorem hmsosPhysicalLocalLimit_rawMarkedPatchCover_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∀ F : Finset HexCoord,
      ∃ p : HmsosPalmMarkedPatch F, ω ∈ hmsosRawPalmMarkedPatchCylinder p.val
```
-/
