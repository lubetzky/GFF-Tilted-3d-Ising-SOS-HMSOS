-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicComponentTiles

/-! # Injective tile tests on the embedded physical footprint

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. On a monotone reference, equality of quotient
tiles is equality of the corresponding physical face orbits. An embedded
full footprint therefore retains actual component and slice cardinalities.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The actual reference's geometric quotient tile detects precisely its
oriented physical face orbit, including the automatically positive side. -/
theorem planarHistory_faceOrbit_eq_of_periodicTile_eq {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (q r : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces φ.1) (hr : r ∈ orientedReferenceFaces φ.1)
    (he : sosLocalityFacePeriodicTile n Θ₁ Θ₂ q = sosLocalityFacePeriodicTile n Θ₁ Θ₂ r) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r := by
  let a : SosStackCoverTile n Θ₁ Θ₂ φ :=
    ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q, q, hq, rfl⟩
  let b : SosStackCoverTile n Θ₁ Θ₂ φ :=
    ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r, r, hr, rfl⟩
  have hab : sosStackCoverTileToPeriodicTile (hφ := hφ) a =
      sosStackCoverTileToPeriodicTile (hφ := hφ) b :=
    (sosSmallLocality_tileMap_eq_face a q hq rfl).trans
      (he.trans (sosSmallLocality_tileMap_eq_face b r hr rfl).symm)
  exact congrArg Subtype.val (sosStackCoverTileToPeriodicTile_injective hab)

/-- Embedded full physical faces give an injective quotient projection
on all their actual planar lozenges. -/
theorem planarHistory_tileProjection_injective_of_faceOrbit_injective {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (A : Set OrientedReferenceFace) (hA : A ⊆ orientedReferenceFaces φ.1)
    (hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) A) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (SosLocalPlanarHistory.faceTile '' A) := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ he
  have hqr := hinj hq hr (planarHistory_faceOrbit_eq_of_periodicTile_eq φ hφ q r (hA hq) (hA hr) he)
  exact congrArg SosLocalPlanarHistory.faceTile hqr

end
end TiltedIsing.Impl.Sos
end

/-!
## Actual carrier and test transport

These are construction lemmas for §3.2.3 [`sec:sos-positive-expansion`]; the proof of Lemma 3.20 [`lem:sos-stack-cover`]; §3.2.5 [`sec:sos-mixed-coefficients`]. They are not declarations of the complete
 source node. Statements below are verbatim in their enclosing
namespace and section-variable context.

* Reference quantifiers: `n Θ₁ Θ₂`, `φ`, `hφ` retain the actual period
 lattice and monotone original reference.
* History quantifiers: `h` is the complete unordered planar two-stage
 history; `C` is its actual base overlap component. Outer and inner
 indices retain their actual owner, slot, face normal and stage reference.
* Construction geometry: finite modification windows, adjacent-cube
 embedding, transverse support buffers and footprint injectivity are
 explicit helper inputs. They must be derived from source smallness
 before use in the node; no source node receives these as extra premises.
* Energy clause: isolated energies use the full physical bond sum and
 the actual intermediate inner reference, as required.
* Face and slice clauses: image equalities use complete oriented face
 orbits and actual quotient lozenges. Nonempty incidence carriers discard
 precisely the empty slices; they retain repeated owner incidences.
* Branch clauses: `β` and `L` are the displayed scale parameters; where
 required, `hL` is exactly the source long-row regime `1 < L`.
* Tube clause: closure is the actual positive-area tiling closure of
 the union of open balls around the full center tile carrier.
* Every equivalence or equality below states its complete conclusion in
 the displayed codomain or equation. Auxiliary image/embedding hypotheses
 are construction dependencies, not unproved source-result assumptions.

### `planarHistory_faceOrbit_eq_of_periodicTile_eq`

```lean
theorem planarHistory_faceOrbit_eq_of_periodicTile_eq {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (q r: OrientedReferenceFace)
 (hq: q ∈ orientedReferenceFaces φ.1) (hr: r ∈ orientedReferenceFaces φ.1)
 (he: sosLocalityFacePeriodicTile n Θ₁ Θ₂ q = sosLocalityFacePeriodicTile n Θ₁ Θ₂ r):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r
```

### `planarHistory_tileProjection_injective_of_faceOrbit_injective`

```lean
theorem planarHistory_tileProjection_injective_of_faceOrbit_injective {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (A: Set OrientedReferenceFace) (hA: A ⊆ orientedReferenceFaces φ.1)
 (hinj: Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) A):
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (SosLocalPlanarHistory.faceTile '' A)
```

-/
