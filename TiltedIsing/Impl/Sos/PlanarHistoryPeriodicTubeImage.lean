-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicComponentSliceImages
public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceEnlargement

/-! # Periodic tube images from arbitrary actual tile slices

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A projected open-core tube depends only on
its quotient center tiles. The center carrier need not already have a
chosen planar straight-row presentation.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicTubeImageTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Changing the complete planar center-tile representatives without
changing their quotient image preserves the full projected tube. -/
theorem planarHistory_projectedTube_eq_of_centerTileImage_eq {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (J K : Finset (HexVertex × HexVertex)) (R : ℝ)
    (hJ : (J : Set _) ⊆ surfacePlaquetteImage φ.spin)
    (hK : (K : Set _) ⊆ surfacePlaquetteImage φ.spin)
    (hJK : J.image (projectPeriodicTile n Θ₁ Θ₂) =
      K.image (projectPeriodicTile n Θ₁ Θ₂)) :
    projectPeriodicTile n Θ₁ Θ₂ '' tilingClosure (surfacePlaquetteImage φ.spin)
      (triangularBallUnion (lozengeCenter '' (J : Set _)) R) =
      projectPeriodicTile n Θ₁ Θ₂ '' tilingClosure (surfacePlaquetteImage φ.spin)
      (triangularBallUnion (lozengeCenter '' (K : Set _)) R) := by
  suffices hs : ∀ J K : Finset (HexVertex × HexVertex),
      (J : Set _) ⊆ surfacePlaquetteImage φ.spin →
      (K : Set _) ⊆ surfacePlaquetteImage φ.spin →
      J.image (projectPeriodicTile n Θ₁ Θ₂) ⊆
        K.image (projectPeriodicTile n Θ₁ Θ₂) →
      projectPeriodicTile n Θ₁ Θ₂ '' tilingClosure (surfacePlaquetteImage φ.spin)
      (triangularBallUnion (lozengeCenter '' (J : Set _)) R) ⊆
        projectPeriodicTile n Θ₁ Θ₂ '' tilingClosure (surfacePlaquetteImage φ.spin)
      (triangularBallUnion (lozengeCenter '' (K : Set _)) R) from
    Set.Subset.antisymm (hs J K hJ hK hJK.le) (hs K J hK hJ hJK.ge)
  intro J K hJ hK hJK t ht
  obtain ⟨e, he, rfl⟩ := ht
  obtain ⟨heφ, x, hxe, hxA⟩ :=
    (mem_tilingClosure_open_iff _ (planarHistory_ballUnion_isOpen _ R) e).mp he
  obtain ⟨center, ⟨a, ha, hcenter⟩, hball⟩ := hxA
  subst center
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp
    (hJK (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  obtain ⟨p, hp⟩ := sosSmallLocality_referenceTiles_sameOrbit φ b a (hK hb) (hJ ha) hba
  let δ := diagonalPeriods n Θ₁ Θ₂ p
  have heperiod := periodicReference_tile_period φ p e heφ
  refine ⟨translatedEdge δ e, ?_, heperiod.2⟩
  apply (mem_tilingClosure_open_iff _ (planarHistory_ballUnion_isOpen _ R) _).mpr
  refine ⟨heperiod.1, x + realHex δ,
    (lozengeRegion_translate_mem δ e x).mpr hxe, ?_⟩
  change ∃ c ∈ lozengeCenter '' (K : Set _),
    x + realHex δ ∈ triangularBall c R
  refine ⟨lozengeCenter b, ⟨b, hb, rfl⟩, ?_⟩
  rw [hp, lozengeCenter_translate]
  exact (triangularBall_translate_mem δ x (lozengeCenter a) R).mpr hball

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

### `planarHistory_projectedTube_eq_of_centerTileImage_eq`

```lean
theorem planarHistory_projectedTube_eq_of_centerTileImage_eq {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (J K: Finset (HexVertex × HexVertex)) (R: ℝ)
 (hJ: (J: Set _) ⊆ surfacePlaquetteImage φ.spin)
 (hK: (K: Set _) ⊆ surfacePlaquetteImage φ.spin)
 (hJK: J.image (projectPeriodicTile n Θ₁ Θ₂) =
 K.image (projectPeriodicTile n Θ₁ Θ₂)):
 projectPeriodicTile n Θ₁ Θ₂ '' tilingClosure (surfacePlaquetteImage φ.spin)
 (triangularBallUnion (lozengeCenter '' (J: Set _)) R) =
 projectPeriodicTile n Θ₁ Θ₂ '' tilingClosure (surfacePlaquetteImage φ.spin)
 (triangularBallUnion (lozengeCenter '' (K: Set _)) R)
```

-/
