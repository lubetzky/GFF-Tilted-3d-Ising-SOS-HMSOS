-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch

/-! # Countable clopen Palm reference decoder

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The actual common lift uses the horizontal face at
the origin: `physicalPalmReferenceHeight M z = columnHeight
(matchingSurface M) (z+(1,1))-1`. No integrated heights are supplied as
patch inputs. A decoder datum is a finite raw orientation patch on
which the whole requested reference-height window is determined.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Raw finite matching patches, including their exact orientation values. -/
abbrev HmsosRawMatchingPatch :=
  Σ V : Finset HexVertex, {v : HexVertex // v ∈ V} → Fin 3

instance : Countable HmsosRawMatchingPatch := inferInstance

/-- The raw patch cylinder, without any integrated-height coordinates. -/
def hmsosRawMatchingPatchCylinder (p : HmsosRawMatchingPatch) :
    Set PlaneHoneycombMatching :=
  {M | ∀ v : {v : HexVertex // v ∈ p.1}, M.val v.val = p.2 v}

/-- Exact raw orientation patches are clopen cylinders. -/
theorem hmsosRawMatchingPatchCylinder_isClopen (p : HmsosRawMatchingPatch) :
    IsClopen (hmsosRawMatchingPatchCylinder p) := by
  let f : PlaneHoneycombMatching → ({v : HexVertex // v ∈ p.1} → Fin 3) :=
    fun M v => M.val v.val
  have hf : Continuous f := continuous_pi (fun v =>
    (continuous_apply v.val).comp continuous_subtype_val)
  have he : f ⁻¹' {p.2} = hmsosRawMatchingPatchCylinder p := by
    ext M
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hmsosRawMatchingPatchCylinder,
      Set.mem_setOf_eq, funext_iff, f]
  rw [← he]
  exact (isClopen_discrete ({p.2} : Set ({v : HexVertex // v ∈ p.1} → Fin 3))).preimage hf

/-- A realizable determining raw patch. Its value is the actual Palm
reference-height window of every matching that extends it. Requiring a
realization excludes empty cylinders from the decoder's carrier. -/
abbrev HmsosPalmReferencePatch (F : Finset HexCoord) :=
  {p : HmsosRawMatchingPatch //
    (∃ M : PlaneHoneycombMatching, M ∈ hmsosRawMatchingPatchCylinder p) ∧
    ∃ a : {z : HexCoord // z ∈ F} → ℤ,
      ∀ M ∈ hmsosRawMatchingPatchCylinder p,
        (fun z : {z : HexCoord // z ∈ F} => physicalPalmReferenceHeight M z.val) = a}

instance (F : Finset HexCoord) : Countable (HmsosPalmReferencePatch F) := inferInstance

/-- Decode the reference window from its determining finite raw patch. -/
def hmsosPalmReferencePatchDecode (F : Finset HexCoord) (p : HmsosPalmReferencePatch F) :
    {z : HexCoord // z ∈ F} → ℤ :=
  p.property.2.choose

/-- Exact decoding on every extension of a determining raw patch. -/
theorem hmsosPalmReferencePatchDecode_eq (F : Finset HexCoord)
    (p : HmsosPalmReferencePatch F) (M : PlaneHoneycombMatching)
    (hM : M ∈ hmsosRawMatchingPatchCylinder p.val) :
    hmsosPalmReferencePatchDecode F p =
      fun z : {z : HexCoord // z ∈ F} => physicalPalmReferenceHeight M z.val := by
  exact (p.property.2.choose_spec M hM).symm

/-- Every rooted proper reference admits a finite raw patch decoding its
entire requested physical window in the common Palm lift. -/
theorem hmsosPhysicalLocalLimit_palmReferencePatchCover
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (F : Finset HexCoord) :
    ∃ p : HmsosPalmReferencePatch F, M ∈ hmsosRawMatchingPatchCylinder p.val := by
  obtain ⟨V, hV⟩ := hmsosPhysicalLocalLimit_rawReferencePatch M hgraph hroot
    (F.image (fun z => z + (1, 1)))
  let p : HmsosRawMatchingPatch := ⟨V, fun v => M.val v.val⟩
  have hp : M ∈ hmsosRawMatchingPatchCylinder p := fun _ => rfl
  refine ⟨⟨p, ⟨⟨M, hp⟩, ?_⟩⟩, hp⟩
  refine ⟨fun z => physicalPalmReferenceHeight M z.val, ?_⟩
  intro N hN
  funext z
  unfold physicalPalmReferenceHeight
  rw [hV N (fun v hv => hN ⟨v, hv⟩) (z.val + (1, 1))
    (Finset.mem_image.mpr ⟨z.val, z.property, rfl⟩)]

/-- Countable clopen patch exhaustion on the Palm event, simultaneously
for all finite windows. This uses the internally proved proper-lift
lemma, with no Birkhoff or face-location hypothesis left over. -/
theorem hmsosPhysicalLocalLimit_palmReferencePatchCover_ae
    (L : StationaryErgodicLozengeLaw) :
    ∀ᵐ M ∂L.measure, M.val (blackVertex 0) = 2 →
      ∀ F : Finset HexCoord, ∃ p : HmsosPalmReferencePatch F,
        M ∈ hmsosRawMatchingPatchCylinder p.val := by
  filter_upwards [positive_density_proper_lift_fibers_height_unconditional L] with M hM
  intro hroot F
  exact hmsosPhysicalLocalLimit_palmReferencePatchCover M hM.2.2.1 hroot F

/-- Patch agreement for the reference decoder is exact in every volume:
any two extensions have the same common-root reference window. -/
theorem hmsosPhysicalLocalLimit_palmReferencePatchAgreement
    (F : Finset HexCoord) (p : HmsosPalmReferencePatch F)
    (M N : PlaneHoneycombMatching)
    (hM : M ∈ hmsosRawMatchingPatchCylinder p.val)
    (hN : N ∈ hmsosRawMatchingPatchCylinder p.val) :
    ∀ z ∈ F, physicalPalmReferenceHeight M z = physicalPalmReferenceHeight N z := by
  intro z hz
  exact congrFun ((hmsosPalmReferencePatchDecode_eq F p M hM).symm.trans
    (hmsosPalmReferencePatchDecode_eq F p N hN)) ⟨z, hz⟩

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

### `hmsosRawMatchingPatchCylinder_isClopen`

```lean
theorem hmsosRawMatchingPatchCylinder_isClopen (p : HmsosRawMatchingPatch) :
    IsClopen (hmsosRawMatchingPatchCylinder p)
```

### `hmsosPalmReferencePatchDecode_eq`

```lean
theorem hmsosPalmReferencePatchDecode_eq (F : Finset HexCoord)
    (p : HmsosPalmReferencePatch F) (M : PlaneHoneycombMatching)
    (hM : M ∈ hmsosRawMatchingPatchCylinder p.val) :
    hmsosPalmReferencePatchDecode F p =
      fun z : {z : HexCoord // z ∈ F} => physicalPalmReferenceHeight M z.val
```

### `hmsosPhysicalLocalLimit_palmReferencePatchCover`

```lean
theorem hmsosPhysicalLocalLimit_palmReferencePatchCover
    (M : PlaneHoneycombMatching) (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (F : Finset HexCoord) :
    ∃ p : HmsosPalmReferencePatch F, M ∈ hmsosRawMatchingPatchCylinder p.val
```

### `hmsosPhysicalLocalLimit_palmReferencePatchCover_ae`

```lean
theorem hmsosPhysicalLocalLimit_palmReferencePatchCover_ae
    (L : StationaryErgodicLozengeLaw) :
    ∀ᵐ M ∂L.measure, M.val (blackVertex 0) = 2 →
      ∀ F : Finset HexCoord, ∃ p : HmsosPalmReferencePatch F,
        M ∈ hmsosRawMatchingPatchCylinder p.val
```

### `hmsosPhysicalLocalLimit_palmReferencePatchAgreement`

```lean
theorem hmsosPhysicalLocalLimit_palmReferencePatchAgreement
    (F : Finset HexCoord) (p : HmsosPalmReferencePatch F)
    (M N : PlaneHoneycombMatching)
    (hM : M ∈ hmsosRawMatchingPatchCylinder p.val)
    (hN : N ∈ hmsosRawMatchingPatchCylinder p.val) :
    ∀ z ∈ F, physicalPalmReferenceHeight M z = physicalPalmReferenceHeight N z
```
-/
