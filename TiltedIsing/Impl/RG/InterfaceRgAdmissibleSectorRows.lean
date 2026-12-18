-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorTiles
public import TiltedIsing.Impl.Interface.InterfaceVerticalWallRows
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryIsolatedMarks
import TiltedIsing.Impl.Lozenge.TorusSectorIndex
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Injectivity of active rows on the actual matching cylinder -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The positions of a row of reference plaquettes in an active sorting direction
have distinct tile codes even on an auxiliary matching with short transverse
periods (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). `hrow` says that the listed faces are reference faces,
and `hface` reads their actual cylinder coordinates. -/
theorem auxiliaryContactReferenceTile_row_injective {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector) (i j : Fin 3)
    (hactive : 0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁
      (U.sectorEquiv s).Θ₂ (U.sectorEquiv s).matching i)
    (c : Cube) (I : Finset ℤ)
    (f : ↥I → U.family.Plaquette (some s))
    (hrow : ∀ k, f k ∈ interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)))
    (hface : ∀ k, U.auxiliaryPlaquetteEquiv s (f k) =
      (j, QuotientAddGroup.mk (c + k.val • TiltedIsing.unitVec i))) :
    Function.Injective (fun k => auxiliaryContactReferenceTile U s ⟨f k, hrow k⟩) := by
  let S := U.sectorEquiv s
  have hi : Function.Injective (fun k : ℤ =>
      (QuotientAddGroup.mk (c + k • TiltedIsing.unitVec i) :
        Cube ⧸ S.periodLattice)) :=
    matchingSectorFiber_injective S.n S.Θ₁ S.Θ₂ S.matching i hactive c
  intro k l he
  apply Subtype.ext
  apply hi
  have h := congrArg (fun q => (U.auxiliaryPlaquetteEquiv s q.val).2)
    ((auxiliaryContactReferenceTile U s).injective he)
  change (U.auxiliaryPlaquetteEquiv s (f k)).2 = (U.auxiliaryPlaquetteEquiv s (f l)).2 at h
  simpa only [hface] using h

/-- The tile code reads a lifted reference face by the usual diagonal
projection. This identifies row pieces in the gas with projected lozenge
rows, including on auxiliary sectors. -/
theorem auxiliaryContactReferenceTile_eq_projectPeriodicTile {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (c : Cube) (j : Fin 3) (hc : IsSurfacePlaquette (auxiliaryReference (U.sectorEquiv s)) c j)
    (q : ↥(interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))))
    (hq : U.auxiliaryPlaquetteEquiv s q.val =
      interfaceCylinderPlaquetteProjection (U.sectorEquiv s) (c, j)) :
    let S := U.sectorEquiv s
    auxiliaryContactReferenceTile U s q = projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge c j) := by
  intro S
  let m := S.planeMatching
  obtain ⟨p, hj, hp⟩ := matchingSurface_face m c j hc
  let z : HexCoord ⧸ diagonalLattice S.n S.Θ₁ S.Θ₂ := QuotientAddGroup.mk p
  have hz : auxiliaryReferenceFaceOrbitEquiv S z = auxiliaryContactReferenceEquiv U s q := by
    apply Subtype.ext
    change auxiliaryMatchingFace S z.out = U.auxiliaryPlaquetteEquiv s q.val
    rw [hq, hp, ← hj]
    change auxiliaryMatchingFace S z.out = auxiliaryMatchingFace S p
    have hd : p - z.out ∈ diagonalLattice S.n S.Θ₁ S.Θ₂ :=
      QuotientAddGroup.eq_iff_sub_mem.mp (QuotientAddGroup.out_eq' z).symm
    simpa using (auxiliaryMatchingFace_periodic S z.out ⟨p - z.out, hd⟩).symm
  change (((auxiliaryReferenceFaceOrbitEquiv S).symm (auxiliaryContactReferenceEquiv U s q),
      true), (U.auxiliaryPlaquetteEquiv s q.val).1) = _
  rw [← hz, Equiv.symm_apply_apply, hq, hp, ← hj, matchingFaceCube_edge]
  simp [z, interfaceCylinderPlaquetteProjection, projectPeriodicTile, quotientHex, blackVertex,
    PeriodicHoneycombMatching.mate, lozengeNeighbor]
  exact (edgeOrientation_blackNeighbor p (m.val (blackVertex p))).symm

/-- Read the actual cylinder plaquettes of a reference row as contact labels.
The active-direction check prevents any loss of row length in torus tiles. -/
theorem auxiliaryContactReferenceRow_card {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector) (i j : Fin 3)
    (hactive : 0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁
      (U.sectorEquiv s).Θ₂ (U.sectorEquiv s).matching i)
    (c : Cube) (I : Finset ℤ)
    (hrow : ∀ k : ↥I, IsReferencePlaquette (auxiliaryReference (U.sectorEquiv s))
      (c + k.val • TiltedIsing.unitVec i, j)) :
    let f := fun k : ↥I => (U.auxiliaryPlaquetteEquiv s).symm
      (interfaceCylinderPlaquetteProjection (U.sectorEquiv s) (c + k.val • TiltedIsing.unitVec i, j))
    let hf := fun k : ↥I =>
      (auxiliaryContactFace_equiv_mem U s _ (auxiliaryReference_plaquettes_finite _) (f k)).mpr (by
        simp only [f, Equiv.apply_symm_apply]
        exact Set.mem_image_of_mem _ (hrow k))
    (I.attach.image fun k => auxiliaryContactReferenceTile U s ⟨f k, hf k⟩).card = I.card := by
  intro f hf
  rw [Finset.card_image_of_injective _ (auxiliaryContactReferenceTile_row_injective
    U s i j hactive c I f hf (fun k => (U.auxiliaryPlaquetteEquiv s).apply_symm_apply _)),
    Finset.card_attach]

/-- The full reference wall over a chosen slot of an actual third-stage
defect retains its length in torus tile coordinates (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
The vertical direction is active because the defect exists. -/
theorem auxiliaryHistory_verticalWall_tile_card {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (d : ↥X.history.verticalDefects) (x : Square) (w : Fin 2) :
    let S := U.sectorEquiv s
    let σ := auxiliaryReference S
    let J := verticalWallRow σ x w
    ∃ f : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s σ),
      ∀ k, U.auxiliaryPlaquetteEquiv s (f k).val =
        interfaceCylinderPlaquetteProjection S
          ((x.1, x.2, TiltedIsing.columnHeight σ x - 1 - (k.val : ℤ)), verticalWallNormal w) := by
  intro S σ J
  have hactive : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hd : d.val ∈ X.history.verticalDefects := d.property
    simp only [X.verticalIdentityOfInactive hz, Finset.notMem_empty] at hd
  have hm := auxiliaryReference_isMonotone S
  have hg := graphConfiguration_of_verticalAntitone σ
    (auxiliaryReference_hasFiberEnds S 2 hactive.ne') hm.2.2
  let c : Cube := (x.1, x.2, TiltedIsing.columnHeight σ x - 1)
  let I := (Finset.range J.length).image fun k : ℕ => -(k : ℤ)
  let z (k : Fin J.length) : ↥I :=
    ⟨-(k.val : ℤ), Finset.mem_image_of_mem _ (Finset.mem_range.mpr k.isLt)⟩
  have hz : Function.Injective z := by
    intro a b h
    apply Fin.ext
    have he := congrArg Subtype.val h
    change -(a.val : ℤ) = -(b.val : ℤ) at he
    omega
  let f (k : ↥I) := (U.auxiliaryPlaquetteEquiv s).symm
    (interfaceCylinderPlaquetteProjection S (c + k.val • TiltedIsing.unitVec 2, verticalWallNormal w))
  have hf (k : ↥I) : f k ∈ interfacePerturbedContactFaces U s σ := by
    apply (auxiliaryContactFace_equiv_mem U s σ (auxiliaryReference_plaquettes_finite S) (f k)).mpr
    rw [show U.auxiliaryPlaquetteEquiv s (f k) = _ from Equiv.apply_symm_apply _ _]
    apply Set.mem_image_of_mem
    obtain ⟨l, hl, hkl⟩ := Finset.mem_image.mp k.property
    rw [← hkl]
    have hface := verticalWallRow_face hg hm x w l (Finset.mem_range.mp hl)
    have he : c + (-(l : ℤ)) • TiltedIsing.unitVec 2 =
        (x.1, x.2, TiltedIsing.columnHeight σ x - 1 - (l : ℤ)) := by
      ext <;> simp [c, TiltedIsing.unitVec, sub_eq_add_neg]
    rw [he]
    simp [IsReferencePlaquette, hface.1, hface.2]
  have hi := auxiliaryContactReferenceTile_row_injective U s 2 (verticalWallNormal w)
    hactive c I f hf (fun k => Equiv.apply_symm_apply _ _)
  have hj : Function.Injective (fun k : ↥I => (⟨f k, hf k⟩ : ↥(interfacePerturbedContactFaces U s σ))) :=
    fun _ _ hk => hi (congrArg (auxiliaryContactReferenceTile U s) hk)
  refine ⟨⟨fun k => ⟨f (z k), hf (z k)⟩, hj.comp hz⟩, ?_⟩
  intro k
  change U.auxiliaryPlaquetteEquiv s (f (z k)) = _
  unfold f
  rw [Equiv.apply_symm_apply]
  congr 2
  change c + (-(k.val : ℤ)) • TiltedIsing.unitVec 2 = _
  ext <;> simp [c, TiltedIsing.unitVec, sub_eq_add_neg]

/-- The complete third-stage wall has exactly the projected tile codes of
its straight row on the actual auxiliary matching (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]). -/
theorem auxiliaryHistory_verticalWall_tile_row {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (d : ↥X.history.verticalDefects) (x : Square) (w : Fin 2) :
    let S := U.sectorEquiv s
    let σ := auxiliaryReference S
    let J := verticalWallRow σ x w
    ∃ f : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s σ),
      (∀ k, U.auxiliaryPlaquetteEquiv s (f k).val =
        interfaceCylinderPlaquetteProjection S
          ((x.1, x.2, TiltedIsing.columnHeight σ x - 1 - (k.val : ℤ)), verticalWallNormal w)) ∧
      ∀ k, auxiliaryContactReferenceTile U s (f k) =
        projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile k.val) := by
  intro S σ J
  obtain ⟨f, hf⟩ := auxiliaryHistory_verticalWall_tile_card U s X d x w
  refine ⟨f, hf, fun k => ?_⟩
  have hactive : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 ≠ 0 := by
    intro hz
    have hd : d.val ∈ X.history.verticalDefects := d.property
    simp only [X.verticalIdentityOfInactive hz, Finset.notMem_empty] at hd
  have hm := auxiliaryReference_isMonotone S
  have hg := graphConfiguration_of_verticalAntitone σ (auxiliaryReference_hasFiberEnds S 2 hactive) hm.2.2
  change auxiliaryContactReferenceTile U s (f k) =
    projectPeriodicTile S.n S.Θ₁ S.Θ₂ ((verticalWallRow σ x w).tile k.val)
  rw [verticalWallRow_tile]
  exact auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _
    (verticalWallRow_face hg hm x w k.val k.isLt) _ (hf k)

end
end TiltedIsing.Impl.RG
