-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSpinLift

/-! # Countable finite-patch decoder of the common physical pair

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Inputs are finite raw matching orientations and a
complete marked-list class in one common lift. The carrier consists of
realizable determining inputs, and the output is the actual pair of
physical heights on the target window. No off-carrier value is needed.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Finite raw orientations, the observed triangle window, and its whole
common-lift marked list. All three inputs have countable carriers. -/
abbrev HmsosPalmMarkedPatchCode :=
  HmsosRawMatchingPatch × (Finset HexVertex × HmsosPlanarCommonList)

instance : Countable HmsosPalmMarkedPatchCode := inferInstance

/-- The actual physical pair in the common horizontal-face lift,
restricted to one finite physical window. -/
def hmsosPalmDecodedWindow (F : Finset HexCoord) (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends)) :
    {z : HexCoord // z ∈ F} → ℤ × ℤ :=
  fun z => (physicalPalmReferenceHeight M z.val,
    hmsosPhysicalHeightOfSpin
      (hmsosPlanarDecodedSpin (hmsosPalmPlanarReference M hends) σ) z.val)

/-- A canonical planar sample realizes a raw patch and the exact full
common-list value recorded in its code. -/
def HmsosRealizesPalmMarkedPatch (p : HmsosPalmMarkedPatchCode)
    (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends)) : Prop :=
  M ∈ hmsosRawMatchingPatchCylinder p.1 ∧
    hmsosPlanarMarkedObservation (hmsosPalmPlanarReference M hends) σ p.2.1 = p.2.2

/-- Realizable finite marked patches that determine the physical window
on their entire source carrier of actual planar realizations. -/
abbrev HmsosPalmMarkedPatch (F : Finset HexCoord) :=
  {p : HmsosPalmMarkedPatchCode //
    (∃ (M : PlaneHoneycombMatching)
      (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
      (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends)),
        HmsosRealizesPalmMarkedPatch p M hends σ) ∧
    ∃ a : {z : HexCoord // z ∈ F} → ℤ × ℤ,
      ∀ (M : PlaneHoneycombMatching)
        (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
        (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends)),
        HmsosRealizesPalmMarkedPatch p M hends σ →
          hmsosPalmDecodedWindow F M hends σ = a}

instance (F : Finset HexCoord) : Countable (HmsosPalmMarkedPatch F) := inferInstance

/-- Decode every realizable determining marked patch. -/
def hmsosPalmMarkedPatchDecode (F : Finset HexCoord) (p : HmsosPalmMarkedPatch F) :
    {z : HexCoord // z ∈ F} → ℤ × ℤ := p.property.2.choose

/-- Decoding gives exactly the actual common physical pair for every
realization of the finite input, not only a chosen representative. -/
theorem hmsosPalmMarkedPatchDecode_eq (F : Finset HexCoord)
    (p : HmsosPalmMarkedPatch F) (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends))
    (hp : HmsosRealizesPalmMarkedPatch p.val M hends σ) :
    hmsosPalmMarkedPatchDecode F p = hmsosPalmDecodedWindow F M hends σ :=
  (p.property.2.choose_spec M hends σ hp).symm

/-- The exact finite-input cylinder in the raw matching/decorated space.
The mark observation is discrete and includes every changed cube. -/
def hmsosPalmMarkedPatchCylinder (p : HmsosPalmMarkedPatchCode) :
    Set (PlaneHoneycombMatching × HmsosCommonDecoration) :=
  {ω | ω.1 ∈ hmsosRawMatchingPatchCylinder p.1 ∧ ω.2 p.2.1 = .inl p.2.2}

theorem hmsosPalmMarkedPatchCylinder_isClopen (p : HmsosPalmMarkedPatchCode) :
    IsClopen (hmsosPalmMarkedPatchCylinder p) := by
  exact ((hmsosRawMatchingPatchCylinder_isClopen p.1).preimage continuous_fst).inter
    ((hmsosCommonMarkedList_singleton_isClopen (.inl p.2.2)).preimage
      ((continuous_apply p.2.1).comp continuous_snd))

/-- Every canonical proper planar sample has a determining finite raw
matching/complete-list patch for every finite physical window. -/
theorem hmsosPhysicalLocalLimit_palmMarkedPatchCover
    (F : Finset HexCoord) (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends)) :
    ∃ p : HmsosPalmMarkedPatch F, HmsosRealizesPalmMarkedPatch p.val M hends σ := by
  obtain ⟨V, A, hdet⟩ := hmsosPhysicalLocalLimit_rawPhysicalPatch M hends σ F
  let p : HmsosPalmMarkedPatchCode :=
    (⟨V, fun v => M.val v.val⟩,
      A, hmsosPlanarMarkedObservation (hmsosPalmPlanarReference M hends) σ A)
  have hp : HmsosRealizesPalmMarkedPatch p M hends σ := ⟨fun _ => rfl, rfl⟩
  refine ⟨⟨p, ⟨⟨M, hends, σ, hp⟩, ?_⟩⟩, hp⟩
  refine ⟨hmsosPalmDecodedWindow F M hends σ, ?_⟩
  intro N hN η hη
  have hd := hdet N hN η (fun v hv => hη.1 ⟨v, hv⟩) hη.2.symm
  funext z
  exact Prod.ext (hd z.val z.property).1 (hd z.val z.property).2

/-- The proper-lift law supplies the patch cover almost surely,
simultaneously for all compatible planar decorations and finite physical
windows. No moment, tail, or reconstruction premise is used here. -/
theorem hmsosPhysicalLocalLimit_palmMarkedPatchCover_ae (L : StationaryErgodicLozengeLaw) :
    ∀ᵐ M ∂L.measure,
      ∃ hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M),
        ∀ (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends))
          (F : Finset HexCoord),
          ∃ p : HmsosPalmMarkedPatch F, HmsosRealizesPalmMarkedPatch p.val M hends σ := by
  filter_upwards [positive_density_proper_lift_fibers_height_unconditional L] with M hM
  exact ⟨hM.1, fun σ F => hmsosPhysicalLocalLimit_palmMarkedPatchCover F M hM.1 σ⟩

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These are construction helpers for the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`] and the source
Palm identification at §6.2.3 [`sec:hmsos-rooting`], not registrations of the parent
physical-local-limit or GFF theorem.

- Reference hypotheses: `φ`, `τ`, and `M`, `N` range over the displayed
  whole carriers; `hends`/`hN` are the coordinate-end conclusions of the
  proved positive-density proper-lift lemma.
- Defect hypotheses: `σ`, `η` are actual compatible families, or the
  displayed complete quotient-fiber states. No trace-only list is used.
- Finite target and input quantifiers: every displayed `F`, `W`, `A`,
  `S`, `V`, patch, and cube is quantified as in its exact statement.
- Reference and list agreement: `href`, `hq`, and patch realization
  predicates are finite input comparison conditions, not hypotheses
  added to the source parent. They are discharged at the deterministic
  construction layer where the statements say so.
- Palm and Gibbs normalization: `β`, `hβ`, and the positive sector
  parameters use the actual complete physical partition function; the
  finite-volume representation keeps the complete orbit data.
- The helper `...finiteVolumeRepresentation_of_decoder` retains its
  explicit pathwise `hdecode` premise. It is not a proof that the actual
  quotient-list decoder has that premise.
- Exact decoded values, finite patch existence, full-measure covers,
  finite-volume identities, and clopen/finite-dependence conclusions
  appear verbatim below. Every existential finite patch is constructed,
  with no tail bound or uniform defect-size cutoff as a premise.

### `hmsosPalmMarkedPatchDecode_eq`

```lean
theorem hmsosPalmMarkedPatchDecode_eq (F : Finset HexCoord)
    (p : HmsosPalmMarkedPatch F) (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends))
    (hp : HmsosRealizesPalmMarkedPatch p.val M hends σ) :
    hmsosPalmMarkedPatchDecode F p = hmsosPalmDecodedWindow F M hends σ
```

### `hmsosPalmMarkedPatchCylinder_isClopen`

```lean
theorem hmsosPalmMarkedPatchCylinder_isClopen (p : HmsosPalmMarkedPatchCode) :
    IsClopen (hmsosPalmMarkedPatchCylinder p)
```

### `hmsosPhysicalLocalLimit_palmMarkedPatchCover`

```lean
theorem hmsosPhysicalLocalLimit_palmMarkedPatchCover
    (F : Finset HexCoord) (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends)) :
    ∃ p : HmsosPalmMarkedPatch F, HmsosRealizesPalmMarkedPatch p.val M hends σ
```

### `hmsosPhysicalLocalLimit_palmMarkedPatchCover_ae`

```lean
theorem hmsosPhysicalLocalLimit_palmMarkedPatchCover_ae (L : StationaryErgodicLozengeLaw) :
    ∀ᵐ M ∂L.measure,
      ∃ hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M),
        ∀ (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends))
          (F : Finset HexCoord),
          ∃ p : HmsosPalmMarkedPatch F, HmsosRealizesPalmMarkedPatch p.val M hends σ
```
-/
