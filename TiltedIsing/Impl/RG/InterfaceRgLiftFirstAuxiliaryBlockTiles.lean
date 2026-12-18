-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryNormalizedCopy
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTiles
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.RG.HmsosRgGeometricLift

/-! # Torus tiles of the actual expanded block copy -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The torus tiles in the expanded footprint of the whole block. -/
def auxiliaryLiftFirstBlockExpandedTiles {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S) :
    Set (PeriodicTile S.n S.Θ₁ S.Θ₂) :=
  (fun f : OrientedReferenceFace => projectPeriodicTile S.n S.Θ₁ S.Θ₂
    (plaquetteEdge f.1.1 f.1.2)) '' (⋃ C : AuxiliaryLiftFirstBaseComponent X,
      cylLiftFirstInterfaceExpandedFootprint X.history C)

/-- Physical face orbits determine their projected torus tile. -/
theorem liftFirst_tile_of_orbit_eq {S : InterfaceMatchingSector} (f g : OrientedReferenceFace)
    (h : cylOrientedFace (auxiliaryPeriodMap S) f = cylOrientedFace (auxiliaryPeriodMap S) g) :
    projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge f.1.1 f.1.2) =
      projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge g.1.1 g.1.2) := by
  obtain ⟨p, rfl⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift (auxiliaryPeriodMap S) f g).mp h
  change projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge (g.1.1 + matchingPeriodHom S.planeMatching p) g.1.2) = _
  rw [plaquetteEdge_translate, diagProj_matchingPeriodHom]
  have hb : (plaquetteEdge g.1.1 g.1.2).1.2 = true := by
    rcases g with ⟨⟨c, i⟩, b⟩
    fin_cases i <;> rfl
  exact projectPeriodicTile_translate_period p.val p.property _ hb

private theorem expandedTiles_of_orbit_image {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) {F : Set OrientedReferenceFace}
    (h : {f | f ∈ auxiliaryLiftFirstExpandedFaces X} = cylOrientedFace (auxiliaryPeriodMap S) '' F) :
    auxiliaryLiftFirstBlockExpandedTiles X =
      (fun f : OrientedReferenceFace => projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge f.1.1 f.1.2)) '' F := by
  have hE : cylOrientedFace (auxiliaryPeriodMap S) ''
      (⋃ C : AuxiliaryLiftFirstBaseComponent X, cylLiftFirstInterfaceExpandedFootprint X.history C) =
      cylOrientedFace (auxiliaryPeriodMap S) '' F := by
    rw [Set.image_iUnion]
    exact (liftFirst_expandedFaces_coe X).symm.trans h
  ext q
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨g, hg, he⟩ := hE ▸ (show cylOrientedFace (auxiliaryPeriodMap S) f ∈
      cylOrientedFace (auxiliaryPeriodMap S) ''
        (⋃ C : AuxiliaryLiftFirstBaseComponent X, cylLiftFirstInterfaceExpandedFootprint X.history C)
      from ⟨f, hf, rfl⟩)
    exact ⟨g, hg, liftFirst_tile_of_orbit_eq g f he⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨g, hg, he⟩ := hE.symm ▸ (show cylOrientedFace (auxiliaryPeriodMap S) f ∈
      cylOrientedFace (auxiliaryPeriodMap S) '' F from ⟨f, hf, rfl⟩)
    exact ⟨g, hg, liftFirst_tile_of_orbit_eq g f he⟩

/-- A common rooted expanded face mask gives exactly the same torus tiles on
the source and destination matching. -/
theorem liftFirst_blockExpandedTiles_eq_of_rootedCopy
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (X : AuxiliaryInterfaceHistory (interfaceMatchingSectorOf n a b hn M))
    (Y : AuxiliaryInterfaceHistory (interfaceMatchingSectorOf n a b hn N))
    {W : Set HexVertex} {t : Cube} (ht : diagProj t = 0)
    (copy : AuxiliaryLiftFirstRootedFaceCopy (auxiliaryPeriodMap (interfaceMatchingSectorOf n a b hn M))
      (auxiliaryPeriodMap (interfaceMatchingSectorOf n a b hn N)) W t
      {f | f ∈ auxiliaryLiftFirstExpandedFaces X} {f | f ∈ auxiliaryLiftFirstExpandedFaces Y}) :
    auxiliaryLiftFirstBlockExpandedTiles X = auxiliaryLiftFirstBlockExpandedTiles Y := by
  obtain ⟨F, _, hx, hy⟩ := copy
  refine (expandedTiles_of_orbit_image X hx).trans (Eq.trans ?_ (expandedTiles_of_orbit_image Y hy).symm)
  have equiv (f : OrientedReferenceFace) :
      projectPeriodicTile n a b (plaquetteEdge (orientedFaceShift t f).1.1 (orientedFaceShift t f).1.2) =
        projectPeriodicTile n a b (plaquetteEdge f.1.1 f.1.2) := by
    change projectPeriodicTile n a b (plaquetteEdge (f.1.1 + t) f.1.2) = _
    rw [plaquetteEdge_translate, ht]
    simp [translateHex]
  ext q
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨orientedFaceShift t f, ⟨f, hf, rfl⟩, equiv f⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, he⟩
    exact ⟨f, hf, (equiv f).symm.trans he⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s

/-- Reading a normalized block footprint in contact coordinates gives its exact expanded tiles. -/
theorem auxiliaryLiftFirstNormalizedBlockFootprint_tiles
    (B : AuxiliaryLiftFirstNormalizedBlock S₀) :
    auxiliaryLiftFirstBlockExpandedTiles B.val =
      ((auxiliaryLiftFirstNormalizedBlockFootprint U s B).subtype
        (· ∈ interfacePerturbedContactFaces U s (auxiliaryReference S₀))).map
        (auxiliaryContactReferenceTile U s) := by
  classical
  ext tile
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hf
    let v := cylOrientedFace (auxiliaryPeriodMap S₀) f
    have hv : v ∈ auxiliaryLiftFirstExpandedFootprint B.val C := by
      change v ∈ (auxiliaryLiftFirstExpandedFootprint B.val C : Set _)
      rw [auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset]
      exact ⟨f, hC, rfl⟩
    have hE : v ∈ auxiliaryLiftFirstExpandedFaces B.val := by
      unfold auxiliaryLiftFirstExpandedFaces
      rw [Finset.mem_biUnion]
      exact ⟨C, Finset.mem_univ _, hv⟩
    let p := (U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S₀ f.1)
    have hp : p ∈ auxiliaryLiftFirstNormalizedBlockFootprint U s B := Finset.mem_image_of_mem _ hE
    let q : ↥(interfacePerturbedContactFaces U s (auxiliaryReference S₀)) :=
      ⟨p, auxiliaryLiftFirstExpandedFaces_contact_subset U s B.val hp⟩
    obtain ⟨_, hface⟩ := orientedReferenceFace_positive_of_monotone _
      (auxiliaryReference_isMonotone S₀) f hC.1
    exact Finset.mem_map.mpr ⟨q, Finset.mem_subtype.mpr hp,
      auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hface q
        (Equiv.apply_symm_apply _ _)⟩
  · intro ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨v, hv, hq⟩ := Finset.mem_image.mp (Finset.mem_subtype.mp hq)
    obtain ⟨C, _, hv⟩ := Finset.mem_biUnion.mp hv
    change v ∈ (auxiliaryLiftFirstExpandedFootprint B.val C : Set _) at hv
    rw [auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset] at hv
    obtain ⟨f, hf, rfl⟩ := hv
    obtain ⟨_, hface⟩ := orientedReferenceFace_positive_of_monotone _
      (auxiliaryReference_isMonotone S₀) f hf.1
    have he := auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hface q
      (by rw [← hq, Equiv.apply_symm_apply]; rfl)
    exact ⟨f, Set.mem_iUnion.mpr ⟨C, hf⟩, he.symm⟩

end
end TiltedIsing.Impl.RG
