-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatchDecoder
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPatchAgreement

/-! # The actual sorted common Palm lift from raw matching data

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The translation by `(1,1,1)` converts the canonical
matching-surface normalization to the horizontal-face common lift in
`physicalPalmReferenceHeight`. Fixed spin queries depend on finitely
many raw orientation coordinates, including after sorting relabeling.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Sorting coordinates of the common horizontal-face lift. -/
def hmsosPalmSortedReferenceSpin (M : PlaneHoneycombMatching) (c : Cube) : Bool :=
  matchingSurface M (footprintSortCube c + (1, 1, 1))

private theorem palmSortedReference_fiber (M : PlaneHoneycombMatching)
    (i : Fin 3) (c : Cube) (k : ℤ) :
    fiber i (hmsosPalmSortedReferenceSpin M) c k =
      fiber (footprintSortAxis i) (matchingSurface M)
        (footprintSortCube c + (1, 1, 1)) (k + 1) := by
  fin_cases i <;> rfl

/-- The sorted common lift is monotone on every matching. -/
theorem hmsosPalmSortedReferenceSpin_monotone (M : PlaneHoneycombMatching) :
    Monotone3 (hmsosPalmSortedReferenceSpin M) := by
  intro c i hc
  have h := matchingSurface_monotone M (footprintSortCube c + (1, 1, 1))
    (footprintSortAxis i) hc
  have he : footprintSortCube (c - TiltedIsing.unitVec i) + (1, 1, 1) =
      (footprintSortCube c + (1, 1, 1)) - TiltedIsing.unitVec (footprintSortAxis i) := by
    fin_cases i <;> ext <;> simp [footprintSortCube, footprintSortAxis, TiltedIsing.unitVec] <;> omega
  change matchingSurface M (footprintSortCube (c - TiltedIsing.unitVec i) + (1, 1, 1)) = true
  rw [he]
  exact h

/-- Coordinate ends pass to the translated sorting lift. -/
theorem hmsosPalmSortedReferenceSpin_ends (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) :
    ∀ i : Fin 3, HasFiberEnds i (hmsosPalmSortedReferenceSpin M) := by
  intro i c
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ :=
    hends (footprintSortAxis i) (footprintSortCube c + (1, 1, 1))
  refine ⟨⟨L - 1, ?_⟩, ⟨R - 1, ?_⟩⟩
  · intro k hk
    rw [palmSortedReference_fiber]
    exact hL (k + 1) (by omega)
  · intro k hk
    rw [palmSortedReference_fiber]
    exact hR (k + 1) (by omega)

/-- The actual planar reference in the source's common Palm lift.
The ends are supplied by the proved positive-density proper-lift lemma. -/
def hmsosPalmPlanarReference (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) : PlanarFootprintReference where
  spin := hmsosPalmSortedReferenceSpin M
  monotone := hmsosPalmSortedReferenceSpin_monotone M
  ends := hmsosPalmSortedReferenceSpin_ends M hends

/-- Physical height of the constructed lift agrees exactly with the
Palm reference height, including its origin convention. -/
theorem hmsosPalmPlanarReference_physicalHeight (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) (z : HexCoord) :
    hmsosReferencePhysicalHeight (hmsosPalmPlanarReference M hends) z =
      physicalPalmReferenceHeight M z := by
  have hg := footprintStack_graph (matchingSurface M) (matchingSurface_monotone M) (hends 2)
  have hcol : fiber 1 (hmsosPalmPlanarReference M hends).spin (z.2, 0, z.1) =
      fun k => decide (k < physicalPalmReferenceHeight M z) := by
    funext k
    dsimp only [hmsosPalmPlanarReference, hmsosPalmSortedReferenceSpin, fiber,
      setCubeCoord, footprintSortCube, Prod.mk_add_mk]
    have hk := hg (z + (1, 1)) (k + 1)
    dsimp only [Prod.fst_add, Prod.snd_add] at hk
    rw [hk]
    apply Bool.decide_congr
    unfold physicalPalmReferenceHeight
    omega
  exact (congrArg charge hcol).trans (charge_graphColumn _)

/-- A sorted common-lift spin query is a continuous raw-matching
observable on its entire carrier. -/
theorem hmsosPalmSortedReferenceSpin_continuous (c : Cube) :
    Continuous (fun M : PlaneHoneycombMatching => hmsosPalmSortedReferenceSpin M c) := by
  let q := footprintSortCube c + (1, 1, 1)
  let g : ℤ → Bool := fun h => decide (q.2.2 ≤ h)
  exact (continuous_of_discreteTopology : Continuous g).comp
    (hmsosMatchingHeight_continuous (diagProj q))

/-- A fixed sorted common-lift spin depends on finitely many raw matching
orientations, with the source common-root normalization. -/
theorem hmsosPalmSortedReferenceSpin_finiteDependence (c : Cube) :
    HmsosMatchingFiniteDependence (fun M => hmsosPalmSortedReferenceSpin M c) := by
  obtain ⟨V, hV⟩ := hmsosMatchingHeight_finiteDependence
    (diagProj (footprintSortCube c + (1, 1, 1)))
  refine ⟨V, ?_⟩
  intro M N h
  unfold hmsosPalmSortedReferenceSpin matchingSurface
  have hh := hV M N h
  dsimp only at hh ⊢
  rw [hh]

/-- Every finite reference spin certificate is fixed by one finite raw
orientation patch. In particular this applies to the actual changed-cube
and transition certificate used to anchor quotient defect lists. -/
theorem hmsosPalmSortedReferenceSpin_finitePatch (C : Finset Cube) :
    ∃ V : Finset HexVertex, ∀ M N : PlaneHoneycombMatching,
      (∀ v ∈ V, M.val v = N.val v) →
      ∀ c ∈ C, hmsosPalmSortedReferenceSpin M c = hmsosPalmSortedReferenceSpin N c := by
  choose V hV using hmsosPalmSortedReferenceSpin_finiteDependence
  refine ⟨C.biUnion V, ?_⟩
  intro M N h c hc
  exact hV c M N (fun v hv => h v (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩))

/-- The physical pair on a finite window is determined by a finite raw
matching patch and one complete common-list observation. The reference
lift and the list anchor are constructed internally. -/
theorem hmsosPhysicalLocalLimit_rawPhysicalPatch
    (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends))
    (F : Finset HexCoord) :
    ∃ (V : Finset HexVertex) (A : Finset HexVertex),
      ∀ (N : PlaneHoneycombMatching)
        (hN : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N))
        (η : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference N hN)),
        (∀ v ∈ V, N.val v = M.val v) →
        hmsosPlanarMarkedObservation (hmsosPalmPlanarReference M hends) σ A =
          hmsosPlanarMarkedObservation (hmsosPalmPlanarReference N hN) η A →
        ∀ z ∈ F, physicalPalmReferenceHeight N z = physicalPalmReferenceHeight M z ∧
          hmsosPhysicalHeightOfSpin
              (hmsosPlanarDecodedSpin (hmsosPalmPlanarReference N hN) η) z =
            hmsosPhysicalHeightOfSpin
              (hmsosPlanarDecodedSpin (hmsosPalmPlanarReference M hends) σ) z := by
  let φ := hmsosPalmPlanarReference M hends
  let W := hmsosPhysicalTransitionWindow φ σ F
  let C := hmsosSpinPatchCertificate φ σ W
  obtain ⟨V, hV⟩ := hmsosPalmSortedReferenceSpin_finitePatch C
  refine ⟨V, hmsosSpinWindowTriangles φ W, ?_⟩
  intro N hN η hraw hq
  have href := hV N M hraw
  have hresult := hmsosPhysicalLocalLimit_physicalPatchAgreement φ
    (hmsosPalmPlanarReference N hN) σ η F href hq
  simpa only [φ, hmsosPalmPlanarReference_physicalHeight] using hresult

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

### `hmsosPalmSortedReferenceSpin_monotone`

```lean
theorem hmsosPalmSortedReferenceSpin_monotone (M : PlaneHoneycombMatching) :
    Monotone3 (hmsosPalmSortedReferenceSpin M)
```

### `hmsosPalmSortedReferenceSpin_ends`

```lean
theorem hmsosPalmSortedReferenceSpin_ends (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) :
    ∀ i : Fin 3, HasFiberEnds i (hmsosPalmSortedReferenceSpin M)
```

### `hmsosPalmPlanarReference_physicalHeight`

```lean
theorem hmsosPalmPlanarReference_physicalHeight (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) (z : HexCoord) :
    hmsosReferencePhysicalHeight (hmsosPalmPlanarReference M hends) z =
      physicalPalmReferenceHeight M z
```

### `hmsosPalmSortedReferenceSpin_continuous`

```lean
theorem hmsosPalmSortedReferenceSpin_continuous (c : Cube) :
    Continuous (fun M : PlaneHoneycombMatching => hmsosPalmSortedReferenceSpin M c)
```

### `hmsosPalmSortedReferenceSpin_finiteDependence`

```lean
theorem hmsosPalmSortedReferenceSpin_finiteDependence (c : Cube) :
    HmsosMatchingFiniteDependence (fun M => hmsosPalmSortedReferenceSpin M c)
```

### `hmsosPalmSortedReferenceSpin_finitePatch`

```lean
theorem hmsosPalmSortedReferenceSpin_finitePatch (C : Finset Cube) :
    ∃ V : Finset HexVertex, ∀ M N : PlaneHoneycombMatching,
      (∀ v ∈ V, M.val v = N.val v) →
      ∀ c ∈ C, hmsosPalmSortedReferenceSpin M c = hmsosPalmSortedReferenceSpin N c
```

### `hmsosPhysicalLocalLimit_rawPhysicalPatch`

```lean
theorem hmsosPhysicalLocalLimit_rawPhysicalPatch
    (M : PlaneHoneycombMatching)
    (hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hends))
    (F : Finset HexCoord) :
    ∃ (V : Finset HexVertex) (A : Finset HexVertex),
      ∀ (N : PlaneHoneycombMatching)
        (hN : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N))
        (η : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference N hN)),
        (∀ v ∈ V, N.val v = M.val v) →
        hmsosPlanarMarkedObservation (hmsosPalmPlanarReference M hends) σ A =
          hmsosPlanarMarkedObservation (hmsosPalmPlanarReference N hN) η A →
        ∀ z ∈ F, physicalPalmReferenceHeight N z = physicalPalmReferenceHeight M z ∧
          hmsosPhysicalHeightOfSpin
              (hmsosPlanarDecodedSpin (hmsosPalmPlanarReference N hN) η) z =
            hmsosPhysicalHeightOfSpin
              (hmsosPlanarDecodedSpin (hmsosPalmPlanarReference M hends) σ) z
```
-/
