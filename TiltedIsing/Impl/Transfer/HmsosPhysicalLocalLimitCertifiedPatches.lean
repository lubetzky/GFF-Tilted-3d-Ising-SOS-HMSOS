-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRawPatchCylinders
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitEmbeddedWindowAgreement

/-! # Finite certificates retained by determining patches

See the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The countable code retains a
finite raw reference certificate for all changed cubes and physical
transition queries of its realizing planar list. This strengthens the
previous determining-patch carrier without adding a source premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Auxiliary evidence that a finite input code fixes its realizing
reference on the entire finite transition/change certificate. The
evidence is not an extra observation coordinate. -/
structure HmsosPalmPatchCertificate (F : Finset HexCoord) (p : HmsosPalmMarkedPatchCode) where
  matching : PlaneHoneycombMatching
  ends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface matching)
  family : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference matching ends)
  referencePatch : matching ∈ hmsosRawMatchingPatchCylinder p.1
  triangles : p.2.1 = hmsosSpinWindowTriangles (hmsosPalmPlanarReference matching ends)
    (hmsosPhysicalTransitionWindow (hmsosPalmPlanarReference matching ends) family F)
  list : p.2.2 = hmsosPlanarMarkedObservation (hmsosPalmPlanarReference matching ends) family p.2.1
  fixesReference : ∀ N ∈ hmsosRawMatchingPatchCylinder p.1,
    ∀ c ∈ hmsosSpinPatchCertificate (hmsosPalmPlanarReference matching ends) family
      (hmsosPhysicalTransitionWindow (hmsosPalmPlanarReference matching ends) family F),
      hmsosPalmSortedReferenceSpin N c = hmsosPalmSortedReferenceSpin matching c

/-- Countable certified inputs. An uncountable realization is only
existential evidence for a code in the original countable input space. -/
abbrev HmsosPalmCertifiedPatch (F : Finset HexCoord) :=
  {p : HmsosPalmMarkedPatchCode // Nonempty (HmsosPalmPatchCertificate F p)}

instance (F : Finset HexCoord) : Countable (HmsosPalmCertifiedPatch F) := inferInstance

/-- Fix one certificate per finite code, rather than per sampled state. -/
def hmsosPalmCertifiedPatchCertificate (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F) :
    HmsosPalmPatchCertificate F p.val := Classical.choice p.property

/-- The physical-window value of the certified code. -/
def hmsosPalmCertifiedPatchDecode (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F) :
    {z : HexCoord // z ∈ F} → ℤ × ℤ :=
  let C := hmsosPalmCertifiedPatchCertificate F p
  hmsosPalmDecodedWindow F C.matching C.ends C.family

/-- The retained finite certificate determines the value on every
planar realization of the original raw code. -/
theorem hmsosPalmCertifiedPatchDecode_eq (F : Finset HexCoord)
    (p : HmsosPalmCertifiedPatch F) (N : PlaneHoneycombMatching)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N))
    (η : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference N he))
    (hp : HmsosRealizesPalmMarkedPatch p.val N he η) :
    hmsosPalmCertifiedPatchDecode F p = hmsosPalmDecodedWindow F N he η := by
  let C := hmsosPalmCertifiedPatchCertificate F p
  have hq : hmsosPlanarMarkedObservation (hmsosPalmPlanarReference C.matching C.ends)
      C.family p.val.2.1 =
      hmsosPlanarMarkedObservation (hmsosPalmPlanarReference N he) η p.val.2.1 :=
    C.list.symm.trans hp.2.symm
  rw [C.triangles] at hq
  have h := hmsosPhysicalLocalLimit_physicalPatchAgreement
    (hmsosPalmPlanarReference C.matching C.ends) (hmsosPalmPlanarReference N he)
    C.family η F (C.fixesReference N hp.1) hq
  change hmsosPalmDecodedWindow F C.matching C.ends C.family = _
  funext z
  apply Prod.ext
  · simpa only [hmsosPalmDecodedWindow, hmsosPalmPlanarReference_physicalHeight]
      using (h z.val z.property).1.symm
  · exact (h z.val z.property).2.symm

/-- Every certified code is an actual determining patch on the original
carrier, not a replacement decoder premise. -/
def hmsosPalmCertifiedPatch_toMarkedPatch (F : Finset HexCoord)
    (p : HmsosPalmCertifiedPatch F) : HmsosPalmMarkedPatch F := by
  let C := hmsosPalmCertifiedPatchCertificate F p
  refine ⟨p.val, ⟨?_, hmsosPalmCertifiedPatchDecode F p, ?_⟩⟩
  · exact ⟨C.matching, C.ends, C.family, C.referencePatch, C.list.symm⟩
  · intro N he η hp
    exact (hmsosPalmCertifiedPatchDecode_eq F p N he η hp).symm

/-- The stronger certified inputs still cover every proper canonical
planar sample. The finite spin certificate is constructed internally. -/
theorem hmsosPhysicalLocalLimit_certifiedPatchCover
    (F : Finset HexCoord) (M : PlaneHoneycombMatching)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he)) :
    ∃ p : HmsosPalmCertifiedPatch F, HmsosRealizesPalmMarkedPatch p.val M he σ := by
  let φ := hmsosPalmPlanarReference M he
  let W := hmsosPhysicalTransitionWindow φ σ F
  obtain ⟨V, hV⟩ := hmsosPalmSortedReferenceSpin_finitePatch (hmsosSpinPatchCertificate φ σ W)
  let A := hmsosSpinWindowTriangles φ W
  let p : HmsosPalmMarkedPatchCode :=
    (⟨V, fun v => M.val v.val⟩, A, hmsosPlanarMarkedObservation φ σ A)
  have hp : M ∈ hmsosRawMatchingPatchCylinder p.1 := fun _ => rfl
  refine ⟨⟨p, ⟨⟨M, he, σ, hp, rfl, rfl, ?_⟩⟩⟩, hp, rfl⟩
  intro N hN c hc
  exact hV N M (fun v hv => hN ⟨v, hv⟩) c hc

/-- Every raw valid sample with its proper matching realization has a
certified clopen patch, for every physical window simultaneously. -/
theorem hmsosPhysicalLocalLimit_rawCertifiedPatchCover
    (ω : HmsosCommonDiagonalData) (hω : HmsosValidPlanarDiagonalData ω)
    (M : PlaneHoneycombMatching) (hM : hmsosRawMatchingObservation M = ω.1)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) (F : Finset HexCoord) :
    ∃ p : HmsosPalmCertifiedPatch F, ω ∈ hmsosRawPalmMarkedPatchCylinder p.val := by
  obtain ⟨σ, hσ⟩ := hmsosPhysicalLocalLimit_canonicalRealization ω hω M hM he
  obtain ⟨p, hp⟩ := hmsosPhysicalLocalLimit_certifiedPatchCover F M he σ
  refine ⟨p, ?_⟩
  change (ω.1, ω.2) ∈ _
  rw [← hM]
  apply (hmsosRawPalmMarkedPatchCylinder_matching p.val M ω.2).mpr
  refine ⟨hp.1, ?_⟩
  rw [hσ p.val.2.1]
  exact congrArg Sum.inl hp.2

/-- The certified countable clopen cover has full measure for the actual
raw joint limit. No additional support or extension premise is assumed. -/
theorem hmsosPhysicalLocalLimit_rawCertifiedPatchCover_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∀ F : Finset HexCoord,
      ∃ p : HmsosPalmCertifiedPatch F, ω ∈ hmsosRawPalmMarkedPatchCylinder p.val := by
  filter_upwards [hvalid,
    hmsosPhysicalLocalLimit_canonicalPatchCover_ae M₀ Q hvalid L hmarg,
    hmsosPhysicalLocalLimit_rawReference_realizable_ae Q L hmarg] with ω hω hc hr
  obtain ⟨⟨he, σ, hσ⟩, _⟩ := hc
  have hM : hmsosRawMatchingObservation (hmsosRawMatchingRealization M₀ ω.1) = ω.1 := by
    obtain ⟨M, hM⟩ := hr
    rw [← hM, hmsosRawMatchingRealization_encode]
  exact fun F => hmsosPhysicalLocalLimit_rawCertifiedPatchCover ω hω _ hM he F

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

### `hmsosPalmCertifiedPatchCertificate`

```lean
def hmsosPalmCertifiedPatchCertificate (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F) :
    HmsosPalmPatchCertificate F p.val := Classical.choice p.property

/-- The physical-window value of the certified code. -/
def hmsosPalmCertifiedPatchDecode (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F) :
    {z : HexCoord // z ∈ F} → ℤ × ℤ
```

### `hmsosPalmCertifiedPatchDecode`

```lean
def hmsosPalmCertifiedPatchDecode (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F) :
    {z : HexCoord // z ∈ F} → ℤ × ℤ
```

### `hmsosPalmCertifiedPatchDecode_eq`

```lean
theorem hmsosPalmCertifiedPatchDecode_eq (F : Finset HexCoord)
    (p : HmsosPalmCertifiedPatch F) (N : PlaneHoneycombMatching)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N))
    (η : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference N he))
    (hp : HmsosRealizesPalmMarkedPatch p.val N he η) :
    hmsosPalmCertifiedPatchDecode F p = hmsosPalmDecodedWindow F N he η
```

### `hmsosPalmCertifiedPatch_toMarkedPatch`

```lean
def hmsosPalmCertifiedPatch_toMarkedPatch (F : Finset HexCoord)
    (p : HmsosPalmCertifiedPatch F) : HmsosPalmMarkedPatch F
```

### `hmsosPhysicalLocalLimit_certifiedPatchCover`

```lean
theorem hmsosPhysicalLocalLimit_certifiedPatchCover
    (F : Finset HexCoord) (M : PlaneHoneycombMatching)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he)) :
    ∃ p : HmsosPalmCertifiedPatch F, HmsosRealizesPalmMarkedPatch p.val M he σ
```

### `hmsosPhysicalLocalLimit_rawCertifiedPatchCover`

```lean
theorem hmsosPhysicalLocalLimit_rawCertifiedPatchCover
    (ω : HmsosCommonDiagonalData) (hω : HmsosValidPlanarDiagonalData ω)
    (M : PlaneHoneycombMatching) (hM : hmsosRawMatchingObservation M = ω.1)
    (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) (F : Finset HexCoord) :
    ∃ p : HmsosPalmCertifiedPatch F, ω ∈ hmsosRawPalmMarkedPatchCylinder p.val
```

### `hmsosPhysicalLocalLimit_rawCertifiedPatchCover_ae`

```lean
theorem hmsosPhysicalLocalLimit_rawCertifiedPatchCover_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∀ F : Finset HexCoord,
      ∃ p : HmsosPalmCertifiedPatch F, ω ∈ hmsosRawPalmMarkedPatchCylinder p.val
```
-/
