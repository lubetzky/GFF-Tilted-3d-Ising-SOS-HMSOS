-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusTileTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWindowAmbientSlots
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargedCopy
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBlockTiles

/-! # Native torus tile sets of the ambient retained rows -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)

/-- The image of a full retained orbit mask is read on any set of its covering faces. -/
theorem auxiliaryLiftFirstSlotTileImage_of_faces (S : InterfaceMatchingSector)
    (V : Set (CylOrientedFace (auxiliaryPeriodMap S))) (F : Set OrientedReferenceFace)
    (hV : cylOrientedFace (auxiliaryPeriodMap S) '' F = V) :
    auxiliaryLiftFirstSlotTileImage S V =
      (fun q : OrientedReferenceFace => projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge q.1.1 q.1.2)) '' F := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change cylOrientedFace (auxiliaryPeriodMap S) q ∈ V at hq
    rw [← hV] at hq
    obtain ⟨q', hq', he⟩ := hq
    exact ⟨q', hq', liftFirst_tile_of_orbit_eq q' q he⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hV ▸ Set.mem_image_of_mem _ hq, rfl⟩

/-- Including a window in the ambient gas preserves the exact native tile readout of
each retained slot. This holds for entire slices, without selecting a row representative. -/
theorem auxiliaryLiftFirst_windowAmbient_slotTileImage {n a b : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
    (t : ℝ) (g : (auxiliaryLiftFirstTorusWindowGas U hn M P root t).Config) (L : ℕ) :
    let S := interfaceMatchingSectorOf n a b hn M
    let s := U.sectorEquiv.symm S
    let hS := U.sectorEquiv.apply_symm_apply S
    let g' := g.embDomain (auxiliaryLiftFirstWindowObjectEmbedding U hn M P root t)
    ∃ E : AuxiliaryLiftFirstTorusWindowLongSlots U hn M P root t g L ≃
      AuxiliaryLiftFirstLongSlots U s t g' L,
      ∀ j, let k := E j
        auxiliaryLiftFirstReferenceTileRebase hS '' auxiliaryLiftFirstSlotTileImage (U.sectorEquiv s)
          (auxiliaryLiftFirstRetainedSlot k.1.val.val k.2.1 k.2.2.val) =
        auxiliaryLiftFirstSlotTileImage S
          (auxiliaryLiftFirstRetainedSlot j.1.val.val.val j.2.1 j.2.2.val) := by
  intro S s hS g'
  obtain ⟨E, hE⟩ := auxiliaryLiftFirst_windowAmbient_longSlots U hn M P root t g L
  refine ⟨E, fun j => ?_⟩
  let V := auxiliaryLiftFirstRetainedSlot j.1.val.val.val j.2.1 j.2.2.val
  let D := cylOrientedFace (auxiliaryPeriodMap S) ⁻¹' V
  have hD : cylOrientedFace (auxiliaryPeriodMap S) '' D = V := by
    have h : Function.Surjective (cylOrientedFace (auxiliaryPeriodMap S)) := by
      rintro ⟨⟨v, i⟩, c⟩
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective v
      exact ⟨((r, i), c), rfl⟩
    exact h.image_preimage V
  let k := E j
  let V' := auxiliaryLiftFirstRetainedSlot k.1.val.val k.2.1 k.2.2.val
  have hD' : cylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)) '' D = V' := hE j D hD
  change auxiliaryLiftFirstReferenceTileRebase hS '' auxiliaryLiftFirstSlotTileImage (U.sectorEquiv s) V' =
    auxiliaryLiftFirstSlotTileImage S V
  rw [auxiliaryLiftFirstSlotTileImage_of_faces _ _ _ hD',
    auxiliaryLiftFirstSlotTileImage_of_faces _ _ _ hD, Set.image_image]
  apply congrArg (fun f : OrientedReferenceFace → PeriodicTile n a b => f '' D)
  funext q
  exact auxiliaryLiftFirstReferenceTileRebase_project hS _

/-- The rows used in the actual lift-first enlargement read exactly the tile sets of
their retained slices. -/
theorem auxiliaryLiftFirst_rowReadsSlot_tileImage (s : U.family.Sector)
    (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config) (L : ℕ)
    (i : AuxiliaryLiftFirstLongSlots U s t g L) (J : StraightRow)
    (f : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))))
    (h : AuxiliaryLiftFirstRowReadsSlot U s t g L i J f) :
    let S := U.sectorEquiv s
    let V := auxiliaryLiftFirstRetainedSlot i.1.val.val i.2.1 i.2.2.val
    auxiliaryLiftFirstSlotTileImage S V =
      projectPeriodicTile S.n S.Θ₁ S.Θ₂ '' (J.tiles : Set (HexVertex × HexVertex)) := by
  intro S V
  let Ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
  let tiles := projectPeriodicTile S.n S.Θ₁ S.Θ₂
  let code := auxiliaryContactReferenceTile U s
  let read q := auxiliaryOldIncidenceContact U s q
  have translate (q : OrientedReferenceFace) (hq : cylOrientedFace (auxiliaryPeriodMap S) q ∈ V)
      (p : ↥Ref) (hp : p.val = read (cylOrientedFace (auxiliaryPeriodMap S) q)) :
      code p = tiles (plaquetteEdge q.1.1 q.1.2) := by
    obtain ⟨r, hr, he⟩ := hq.1.2
    have hr' := (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S) r hr).2
    have hbond : U.auxiliaryPlaquetteEquiv s p.val = interfaceCylinderPlaquetteProjection S r.1 := by
      rw [hp, ← he]
      exact (U.auxiliaryPlaquetteEquiv s).apply_symm_apply _
    exact (auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hr' p hbond).trans
      (liftFirst_tile_of_orbit_eq r q he)
  have rows : read '' V = Set.range (fun j => (f j).val) := h.2.1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hp : read (cylOrientedFace (auxiliaryPeriodMap S) q) ∈ Set.range (fun j => (f j).val) :=
      rows ▸ Set.mem_image_of_mem read hq
    obtain ⟨j, hj⟩ := hp
    refine ⟨J.tile j.val, Finset.mem_image_of_mem _ (Finset.mem_range.mpr j.isLt), ?_⟩
    exact (h.2.2 j).symm.trans (translate q hq (f j) hj)
  · intro hp
    obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    let k : Fin J.length := ⟨j, Finset.mem_range.mp hj⟩
    have hp : (f k).val ∈ read '' V := rows.symm ▸ Set.mem_range_self k
    obtain ⟨q, hq, hread⟩ := hp
    obtain ⟨r, _, he⟩ := hq.1.2
    have hr : cylOrientedFace (auxiliaryPeriodMap S) r ∈ V := he.symm ▸ hq
    exact ⟨r, hr, (translate r hr (f k) (he.symm ▸ hread.symm)).symm.trans (h.2.2 k)⟩

end
end TiltedIsing.Impl.RG
