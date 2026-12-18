-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMatchingAction
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitStationarity

/-! # Geometric covariance of the actual physical decoding

See the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The moving reference-face anchor
translates the whole family before making the same common rerooting.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Dimers (translatePlaneMatching)
open scoped Classical
noncomputable section

/-- Equality of reference spin functions fixes the whole reference structure. -/
theorem hmsosPlanarReference_eq_of_spin_eq (φ ψ : PlanarFootprintReference)
    (h : φ.spin = ψ.spin) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

/-- Proof-field transport does not change any observation. -/
theorem hmsosPlanarFamily_cast_observation {φ ψ : PlanarFootprintReference} (e : φ = ψ)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    hmsosCommonPlanarObservation ψ (e ▸ σ) A = hmsosCommonPlanarObservation φ σ A := by
  cases e
  rfl

/-- Proof-field transport does not change the glued spin. -/
theorem hmsosPlanarFamily_cast_spin {φ ψ : PlanarFootprintReference} (e : φ = ψ)
    (σ : HmsosPlanarDefectConfiguration φ) :
    hmsosPlanarDecodedSpin ψ (e ▸ σ) = hmsosPlanarDecodedSpin φ σ := by
  cases e
  rfl

/-- The physical column height transforms by the actual lattice vector. -/
theorem hmsosPhysicalHeightOfSpin_latticeShift (v : Cube) (H : Cube → Bool)
    (he : HasFiberEnds 1 H) (z : HexCoord) :
    hmsosPhysicalHeightOfSpin (latticeShiftSpin v H) z =
      hmsosPhysicalHeightOfSpin H (z+(v.2.2,v.1))-v.2.1 := by
  have hq := charge_shift (fiber 1 H (z.2+v.1,0,z.1+v.2.2))
    (he (z.2+v.1,0,z.1+v.2.2)) (-v.2.1)
  change charge (fun k => H (z.2+v.1,k+v.2.1,z.1+v.2.2)) =
    charge (fiber 1 H (z.2+v.1,0,z.1+v.2.2))-v.2.1
  simpa only [fiber,setCubeCoord,sub_neg_eq_add,neg_neg,sub_eq_add_neg] using hq

/-- Every coordinate retains ends after the actual physical rerooting. -/
theorem hmsosPhysicalRerootMatching_ends (M : PlaneHoneycombMatching)
    (he : ∀ i : Fin 3,HasFiberEnds i (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (v : HexCoord) :
    ∀ i : Fin 3,HasFiberEnds i (matchingSurface (physicalRerootMatching M v)) := by
  have hg := footprintStack_graph (matchingSurface M) (matchingSurface_monotone M) (he 2)
  have hs : matchingSurface (physicalRerootMatching M v) =
      sosLocalitySpinShift (v.1,v.2,physicalPalmReferenceHeight M v) (matchingSurface M) := by
    funext c
    exact physicalRerootMatching_surface M v hg hroot c
  rw [hs]
  intro i
  exact planarHistory_shift_ends _ i _ (he i)

/-- The canonical sorted references transform by the physical lattice vector. -/
theorem hmsosPalmReference_physicalReroot (M : PlaneHoneycombMatching)
    (he : ∀ i : Fin 3,HasFiberEnds i (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) (v : HexCoord) :
    hmsosPalmPlanarReference (physicalRerootMatching M v) (hmsosPhysicalRerootMatching_ends M he hroot v) =
      latticeShiftReference (v.2,physicalPalmReferenceHeight M v,v.1) (hmsosPalmPlanarReference M he) := by
  apply hmsosPlanarReference_eq_of_spin_eq
  funext c
  have hg := footprintStack_graph (matchingSurface M) (matchingSurface_monotone M) (he 2)
  change matchingSurface (physicalRerootMatching M v) (footprintSortCube c+(1,1,1)) =
    matchingSurface M (footprintSortCube (c+(v.2,physicalPalmReferenceHeight M v,v.1))+(1,1,1))
  rw [physicalRerootMatching_surface M v hg hroot]
  congr 1
  ext <;> simp [footprintSortCube,physicalPalmReferenceHeight] <;> ring

/-- The same source anchor in original and sorting diagonal coordinates. -/
theorem hmsosPhysicalReroot_anchor_coordinates (M : PlaneHoneycombMatching) (v : HexCoord) :
    let a := physicalHorizontalAnchor M (v+(1,1))
    (a.2-a.1,-a.1) = diagProj (v.2,physicalPalmReferenceHeight M v,v.1) := by
  dsimp only
  ext <;> simp [physicalHorizontalAnchor,physicalPalmReferenceHeight,diagProj,Prod.add_def] <;> ring

/-- The complete physical decoder intertwines the actual Palm face
rerooting on every proper canonical planar sample. -/
theorem hmsosDecodedCommonPair_physicalReroot
    (M : PlaneHoneycombMatching) (he : ∀ i : Fin 3,HasFiberEnds i (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2)
    (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he))
    (D : HmsosCommonDecoration)
    (hD : ∀ A,D A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A)
    (v : HexCoord) :
    hmsosDecodedCommonPair (hmsosCommonDiagonalTranslate (physicalHorizontalAnchor M (v+(1,1)))
      (hmsosRawMatchingObservation M,D)) =
      hmsosPhysicalPairShift v (hmsosDecodedCommonPair (hmsosRawMatchingObservation M,D)) := by
  let φ := hmsosPalmPlanarReference M he
  let V : Cube := (v.2,physicalPalmReferenceHeight M v,v.1)
  let a := physicalHorizontalAnchor M (v+(1,1))
  let N := physicalRerootMatching M v
  let hn := hmsosPhysicalRerootMatching_ends M he hroot v
  let ψ := hmsosPalmPlanarReference N hn
  have href : ψ = latticeShiftReference V φ := hmsosPalmReference_physicalReroot M he hroot v
  let τ : HmsosPlanarDefectConfiguration ψ := href.symm ▸ hmsosPlanarFamilyLatticeShift V φ σ
  let D' := (hmsosCommonDiagonalTranslate a (hmsosRawMatchingObservation M,D)).2
  have hD' : ∀ A,D' A = hmsosCommonPlanarObservation ψ τ A := by
    intro A
    rw [hmsosPlanarFamily_cast_observation, hmsosPlanarFamilyLatticeShift_observation]
    change hmsosCommonMarkedSpatialShift (a.2-a.1,-a.1)
      (D (A.image (translateHex (a.2-a.1,-a.1)))) = _
    rw [hD,hmsosPhysicalReroot_anchor_coordinates]
  have hraw : hmsosCommonDiagonalTranslate a (hmsosRawMatchingObservation M,D) =
      (hmsosRawMatchingObservation N,D') := by
    apply Prod.ext
    · have hN : N = translatePlaneMatching (-a) M := by
        dsimp [N,physicalRerootMatching,a]
        rw [physicalHorizontalAnchor_root M
          (footprintStack_graph (matchingSurface M) (matchingSurface_monotone M) (he 2)) hroot]
        simp
      rw [hN,hmsosRawMatchingObservation_translate]
      rfl
    · rfl
  rw [hraw,hmsosDecodedCommonPair_canonical N hn τ D' hD',
    hmsosDecodedCommonPair_canonical M he σ D hD]
  apply Prod.ext
  · funext z
    change physicalPalmReferenceHeight N z = physicalPalmReferenceHeight M (z+v)-physicalPalmReferenceHeight M v
    dsimp only [physicalPalmReferenceHeight,N]
    rw [physicalRerootMatching_columnHeight M v (z+(1,1))
      (footprintStack_graph (matchingSurface M) (matchingSurface_monotone M) (he 2)) hroot]
    have heq : z+(1,1)+v = z+v+(1,1) := by abel
    rw [heq]
    ring
  · funext z
    change hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin ψ τ) z =
      hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) (z+v)-physicalPalmReferenceHeight M v
    rw [hmsosPlanarFamily_cast_spin,hmsosPlanarDecodedSpin_latticeShift,
      hmsosPhysicalHeightOfSpin_latticeShift V _ (hmsosPlanarDecodedSpin_physicalFiberEnds φ σ)]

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

### `hmsosPlanarReference_eq_of_spin_eq`

```lean
theorem hmsosPlanarReference_eq_of_spin_eq (φ ψ : PlanarFootprintReference)
 (h: φ.spin = ψ.spin): φ = ψ
```

### `hmsosPlanarFamily_cast_observation`

```lean
theorem hmsosPlanarFamily_cast_observation {φ ψ : PlanarFootprintReference} (e: φ = ψ)
 (σ : HmsosPlanarDefectConfiguration φ) (A: Finset HexVertex):
 hmsosCommonPlanarObservation ψ (e ▸ σ) A = hmsosCommonPlanarObservation φ σ A
```

### `hmsosPlanarFamily_cast_spin`

```lean
theorem hmsosPlanarFamily_cast_spin {φ ψ : PlanarFootprintReference} (e: φ = ψ)
 (σ : HmsosPlanarDefectConfiguration φ):
 hmsosPlanarDecodedSpin ψ (e ▸ σ) = hmsosPlanarDecodedSpin φ σ
```

### `hmsosPhysicalHeightOfSpin_latticeShift`

```lean
theorem hmsosPhysicalHeightOfSpin_latticeShift (v: Cube) (H: Cube → Bool)
 (he: HasFiberEnds 1 H) (z: HexCoord):
 hmsosPhysicalHeightOfSpin (latticeShiftSpin v H) z =
 hmsosPhysicalHeightOfSpin H (z+(v.2.2,v.1))-v.2.1
```

### `hmsosPhysicalRerootMatching_ends`

```lean
theorem hmsosPhysicalRerootMatching_ends (M: PlaneHoneycombMatching)
 (he: ∀ i: Fin 3,HasFiberEnds i (matchingSurface M))
 (hroot: M.val (blackVertex 0) = 2) (v: HexCoord):
 ∀ i: Fin 3,HasFiberEnds i (matchingSurface (physicalRerootMatching M v))
```

### `hmsosPalmReference_physicalReroot`

```lean
theorem hmsosPalmReference_physicalReroot (M: PlaneHoneycombMatching)
 (he: ∀ i: Fin 3,HasFiberEnds i (matchingSurface M))
 (hroot: M.val (blackVertex 0) = 2) (v: HexCoord):
 hmsosPalmPlanarReference (physicalRerootMatching M v) (hmsosPhysicalRerootMatching_ends M he hroot v) =
 latticeShiftReference (v.2,physicalPalmReferenceHeight M v,v.1) (hmsosPalmPlanarReference M he)
```

### `hmsosPhysicalReroot_anchor_coordinates`

```lean
theorem hmsosPhysicalReroot_anchor_coordinates (M: PlaneHoneycombMatching) (v: HexCoord):
 let a := physicalHorizontalAnchor M (v+(1,1))
 (a.2-a.1,-a.1) = diagProj (v.2,physicalPalmReferenceHeight M v,v.1)
```

### `hmsosDecodedCommonPair_physicalReroot`

```lean
theorem hmsosDecodedCommonPair_physicalReroot
 (M: PlaneHoneycombMatching) (he: ∀ i: Fin 3,HasFiberEnds i (matchingSurface M))
 (hroot: M.val (blackVertex 0) = 2)
 (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M he))
 (D: HmsosCommonDecoration)
 (hD: ∀ A,D A = hmsosCommonPlanarObservation (hmsosPalmPlanarReference M he) σ A)
 (v: HexCoord):
 hmsosDecodedCommonPair (hmsosCommonDiagonalTranslate (physicalHorizontalAnchor M (v+(1,1)))
 (hmsosRawMatchingObservation M,D)) =
 hmsosPhysicalPairShift v (hmsosDecodedCommonPair (hmsosRawMatchingObservation M,D))
```

-/
