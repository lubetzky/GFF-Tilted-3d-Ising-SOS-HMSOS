-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCertifiedPatches

/-! # A measurable decoder on the whole raw carrier

See the proof of Lemma 6.15 [`lem:physical-reconstruction`]. Disjointifying the countable clopen cover avoids
assuming that arbitrary extensions of matching cylinders agree away
from the matching image. On every canonical planar sample the decoder
has its actual physical meaning, simultaneously on all finite windows.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

noncomputable local instance (F : Finset HexCoord) : Encodable (HmsosPalmCertifiedPatch F) :=
  Encodable.ofCountable _

/-- A natural-number enumeration of the countable certified inputs. -/
def hmsosCertifiedInput (F : Finset HexCoord) (j : ℕ) : Option (HmsosPalmCertifiedPatch F) :=
  Encodable.decode j

/-- The enumerated raw clopen cylinder; unused indices give the empty set. -/
def hmsosCertifiedCylinder (F : Finset HexCoord) (j : ℕ) : Set HmsosCommonDiagonalData :=
  match hmsosCertifiedInput F j with
  | none => ∅
  | some p => hmsosRawPalmMarkedPatchCylinder p.val

/-- The physical value attached to an enumerated finite input. -/
def hmsosCertifiedValue (F : Finset HexCoord) (j : ℕ) :
    {z : HexCoord // z ∈ F} → ℤ × ℤ :=
  match hmsosCertifiedInput F j with
  | none => fun _ => (0, 0)
  | some p => hmsosPalmCertifiedPatchDecode F p

theorem hmsosCertifiedCylinder_isClopen (F : Finset HexCoord) (j : ℕ) :
    IsClopen (hmsosCertifiedCylinder F j) := by
  unfold hmsosCertifiedCylinder
  split
  · exact isClopen_empty
  · exact hmsosRawPalmMarkedPatchCylinder_isClopen _

/-- Prioritize earlier inputs. These cells are clopen on the entire raw
carrier, including nonrealizable edge configurations. -/
def hmsosCertifiedCell (F : Finset HexCoord) (j : ℕ) : Set HmsosCommonDiagonalData :=
  disjointed (hmsosCertifiedCylinder F) j

theorem hmsosCertifiedCell_isClopen (F : Finset HexCoord) (j : ℕ) :
    IsClopen (hmsosCertifiedCell F j) :=
  disjointedRec (fun _ i ht => ht.diff (hmsosCertifiedCylinder_isClopen F i))
    (hmsosCertifiedCylinder_isClopen F j)

/-- A genuine measurable function exists with the prescribed value on
every prioritized cell. No compatibility assumption on raw extensions
is used. Values outside the cover have no role on the proved support. -/
theorem hmsosCertifiedDecoder_exists (F : Finset HexCoord) :
    ∃ decode : HmsosCommonDiagonalData → ({z : HexCoord // z ∈ F} → ℤ × ℤ),
      Measurable decode ∧ ∀ j ω, ω ∈ hmsosCertifiedCell F j →
        decode ω = hmsosCertifiedValue F j := by
  apply exists_measurable_piecewise (hmsosCertifiedCell F)
    (fun j => (hmsosCertifiedCell_isClopen F j).2.measurableSet)
    (fun j _ => hmsosCertifiedValue F j) (fun _ => measurable_const)
  intro i j hij ω hω
  exact (Set.disjoint_left.mp (disjoint_disjointed (hmsosCertifiedCylinder F) hij)
    hω.1 hω.2).elim

/-- The total raw finite-window decoder, fixed independently of the
approximating periods and of the sampled configuration. -/
def hmsosCertifiedDecoder (F : Finset HexCoord) :
    HmsosCommonDiagonalData → ({z : HexCoord // z ∈ F} → ℤ × ℤ) :=
  (hmsosCertifiedDecoder_exists F).choose

theorem hmsosCertifiedDecoder_measurable (F : Finset HexCoord) :
    Measurable (hmsosCertifiedDecoder F) := (hmsosCertifiedDecoder_exists F).choose_spec.1

theorem hmsosCertifiedDecoder_on_cell (F : Finset HexCoord) (j : ℕ)
    (ω : HmsosCommonDiagonalData) (hω : ω ∈ hmsosCertifiedCell F j) :
    hmsosCertifiedDecoder F ω = hmsosCertifiedValue F j :=
  (hmsosCertifiedDecoder_exists F).choose_spec.2 j ω hω

/-- Disjointification retains every certified input in its union. -/
theorem hmsosCertifiedCell_cover_of_patch (F : Finset HexCoord)
    (p : HmsosPalmCertifiedPatch F) (ω : HmsosCommonDiagonalData)
    (hω : ω ∈ hmsosRawPalmMarkedPatchCylinder p.val) :
    ∃ j, ω ∈ hmsosCertifiedCell F j := by
  apply Set.mem_iUnion.mp
  change ω ∈ ⋃ j, disjointed (hmsosCertifiedCylinder F) j
  rw [iUnion_disjointed]
  apply Set.mem_iUnion.mpr
  refine ⟨Encodable.encode p, ?_⟩
  simpa only [hmsosCertifiedCylinder, hmsosCertifiedInput, Encodable.encodek] using hω

/-- The prioritized clopen cells cover the actual raw limit law almost
surely, for every finite physical window. -/
theorem hmsosCertifiedCell_cover_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∀ F : Finset HexCoord,
      ∃ j, ω ∈ hmsosCertifiedCell F j := by
  filter_upwards [hmsosPhysicalLocalLimit_rawCertifiedPatchCover_ae M₀ Q hvalid L hmarg]
    with ω hω
  intro F
  obtain ⟨p, hp⟩ := hω F
  exact hmsosCertifiedCell_cover_of_patch F p ω hp

/-- Exact physical decoding on every canonical planar realization.
The same realization supplies all finite windows; it is not chosen
again when the observation window changes. -/
theorem hmsosCertifiedDecoder_canonical (F : Finset HexCoord)
    (M : PlaneHoneycombMatching) (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he))
    (D : HmsosCommonDecoration)
    (hD : ∀ A, D A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A) :
    hmsosCertifiedDecoder F (hmsosRawMatchingObservation M, D) =
      hmsosPalmDecodedWindow F M he σ := by
  obtain ⟨p, hp⟩ := hmsosPhysicalLocalLimit_certifiedPatchCover F M he σ
  have hpatch : (hmsosRawMatchingObservation M, D) ∈ hmsosRawPalmMarkedPatchCylinder p.val := by
    apply (hmsosRawPalmMarkedPatchCylinder_matching p.val M D).mpr
    exact ⟨hp.1, (hD p.val.2.1).trans (congrArg Sum.inl hp.2)⟩
  obtain ⟨j, hj⟩ := hmsosCertifiedCell_cover_of_patch F p _ hpatch
  rw [hmsosCertifiedDecoder_on_cell F j _ hj]
  have hc := disjointed_subset (hmsosCertifiedCylinder F) j hj
  change (hmsosRawMatchingObservation M, D) ∈ hmsosCertifiedCylinder F j at hc
  cases hcode : hmsosCertifiedInput F j with
  | none => simp [hmsosCertifiedCylinder, hcode] at hc
  | some q =>
    have hq : (M, D) ∈ hmsosPalmMarkedPatchCylinder q.val :=
      (hmsosRawPalmMarkedPatchCylinder_matching q.val M D).mp
        (by simpa only [hmsosCertifiedCylinder, hcode] using hc)
    have hlist : hmsosPlanarMarkedObservation (hmsosPalmPlanarReference M he) σ q.val.2.1 =
        q.val.2.2 := Sum.inl.inj ((hD q.val.2.1).symm.trans hq.2)
    simpa only [hmsosCertifiedValue, hcode] using
      hmsosPalmCertifiedPatchDecode_eq F q M he σ ⟨hq.1, hlist⟩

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

### `hmsosCertifiedInput`

```lean
def hmsosCertifiedInput (F : Finset HexCoord) (j : ℕ) : Option (HmsosPalmCertifiedPatch F)
```

### `hmsosCertifiedCylinder`

```lean
def hmsosCertifiedCylinder (F : Finset HexCoord) (j : ℕ) : Set HmsosCommonDiagonalData
```

### `hmsosCertifiedValue`

```lean
def hmsosCertifiedValue (F : Finset HexCoord) (j : ℕ) :
    {z : HexCoord // z ∈ F} → ℤ × ℤ
```

### `hmsosCertifiedCylinder_isClopen`

```lean
theorem hmsosCertifiedCylinder_isClopen (F : Finset HexCoord) (j : ℕ) :
    IsClopen (hmsosCertifiedCylinder F j)
```

### `hmsosCertifiedCell`

```lean
def hmsosCertifiedCell (F : Finset HexCoord) (j : ℕ) : Set HmsosCommonDiagonalData
```

### `hmsosCertifiedCell_isClopen`

```lean
theorem hmsosCertifiedCell_isClopen (F : Finset HexCoord) (j : ℕ) :
    IsClopen (hmsosCertifiedCell F j)
```

### `hmsosCertifiedDecoder_exists`

```lean
theorem hmsosCertifiedDecoder_exists (F : Finset HexCoord) :
    ∃ decode : HmsosCommonDiagonalData → ({z : HexCoord // z ∈ F} → ℤ × ℤ),
      Measurable decode ∧ ∀ j ω, ω ∈ hmsosCertifiedCell F j →
        decode ω = hmsosCertifiedValue F j
```

### `hmsosCertifiedDecoder`

```lean
def hmsosCertifiedDecoder (F : Finset HexCoord) :
    HmsosCommonDiagonalData → ({z : HexCoord // z ∈ F} → ℤ × ℤ)
```

### `hmsosCertifiedDecoder_measurable`

```lean
theorem hmsosCertifiedDecoder_measurable (F : Finset HexCoord) :
    Measurable (hmsosCertifiedDecoder F) := (hmsosCertifiedDecoder_exists F).choose_spec.1

theorem hmsosCertifiedDecoder_on_cell (F : Finset HexCoord) (j : ℕ)
    (ω : HmsosCommonDiagonalData) (hω : ω ∈ hmsosCertifiedCell F j) :
    hmsosCertifiedDecoder F ω = hmsosCertifiedValue F j
```

### `hmsosCertifiedDecoder_on_cell`

```lean
theorem hmsosCertifiedDecoder_on_cell (F : Finset HexCoord) (j : ℕ)
    (ω : HmsosCommonDiagonalData) (hω : ω ∈ hmsosCertifiedCell F j) :
    hmsosCertifiedDecoder F ω = hmsosCertifiedValue F j
```

### `hmsosCertifiedCell_cover_of_patch`

```lean
theorem hmsosCertifiedCell_cover_of_patch (F : Finset HexCoord)
    (p : HmsosPalmCertifiedPatch F) (ω : HmsosCommonDiagonalData)
    (hω : ω ∈ hmsosRawPalmMarkedPatchCylinder p.val) :
    ∃ j, ω ∈ hmsosCertifiedCell F j
```

### `hmsosCertifiedCell_cover_ae`

```lean
theorem hmsosCertifiedCell_cover_ae
    (M₀ : PlaneHoneycombMatching) (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hvalid : ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), HmsosValidPlanarDiagonalData ω)
    (L : StationaryErgodicLozengeLaw)
    (hmarg : Q.map hmsosForgetDecoration =
      (hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation) :
    ∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∀ F : Finset HexCoord,
      ∃ j, ω ∈ hmsosCertifiedCell F j
```

### `hmsosCertifiedDecoder_canonical`

```lean
theorem hmsosCertifiedDecoder_canonical (F : Finset HexCoord)
    (M : PlaneHoneycombMatching) (he : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he))
    (D : HmsosCommonDecoration)
    (hD : ∀ A, D A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A) :
    hmsosCertifiedDecoder F (hmsosRawMatchingObservation M, D) =
      hmsosPalmDecodedWindow F M he σ
```
-/
