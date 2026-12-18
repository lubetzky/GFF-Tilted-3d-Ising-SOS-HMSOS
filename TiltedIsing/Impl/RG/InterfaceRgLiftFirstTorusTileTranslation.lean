-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusWindowRawGroupTranslation
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRows
import TiltedIsing.Impl.RG.CanonicalReferenceTranslation

/-! # Tile readout of translated lift-first contact patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Tetris TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
local notation "Λ" => diagonalLattice n a b

/-- Read a reference tile in the coordinates of an equal matching sector. -/
def auxiliaryLiftFirstReferenceTileRebase {S T : InterfaceMatchingSector} (h : S = T) :
    PeriodicTile S.n S.Θ₁ S.Θ₂ ≃ PeriodicTile T.n T.Θ₁ T.Θ₂ :=
  Equiv.cast (congrArg (fun A : InterfaceMatchingSector => PeriodicTile A.n A.Θ₁ A.Θ₂) h)

/-- Reading a projected tile commutes with rebasing an equal sector. -/
theorem auxiliaryLiftFirstReferenceTileRebase_project {S T : InterfaceMatchingSector} (h : S = T)
    (q : HexVertex × HexVertex) :
    auxiliaryLiftFirstReferenceTileRebase h (projectPeriodicTile S.n S.Θ₁ S.Θ₂ q) =
      projectPeriodicTile T.n T.Θ₁ T.Θ₂ q := by
  subst T
  rfl

private theorem sourceSurface_of_referenceContact (s : U.family.Sector)
    (p : ↥(interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)))) :
    let S := U.sectorEquiv s
    let b := InterfaceCylinderPlaquette.liftOne S (U.auxiliaryPlaquetteEquiv s p.val)
    IsSurfacePlaquette (auxiliaryReference S) b.1 b.2 := by
  intro S b
  have h := (auxiliaryContactReferenceEquiv U s p).property
  change U.auxiliaryPlaquetteEquiv s p.val ∈ auxiliaryInterfacePlaquettes S (auxiliaryReference S) at h
  have hq : interfaceCylinderPlaquetteProjection S b = U.auxiliaryPlaquetteEquiv s p.val :=
    interfaceCylinderPlaquetteProjection_liftOne _ _
  rw [← hq, auxiliaryInterfacePlaquettes_mem_projection_iff (auxiliaryReference_periodic S) b] at h
  exact (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S)
    (b, auxiliaryReference S b.1) ⟨h, rfl⟩).2

/-- On a translated matching, reference contact faces have exactly the translated native
tile codes, including at quotient seams. -/
theorem auxiliaryLiftFirst_referenceTile_translate (hn : 3 ≤ (n : ℕ)) (v : HexCoord)
    (M : HoneycombTorusMatching Λ) (u : Cube) (hu : diagProj u = sortingTranslation v)
    (href : physicalInterfaceCubeTranslate u (auxiliaryReference (interfaceMatchingSectorOf n a b hn M)) =
      auxiliaryReference (interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching v M))) :
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching v M)
    let s := U.sectorEquiv.symm S
    let s' := U.sectorEquiv.symm S'
    ∀ (hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
      (p : ↥(interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))))
      (q : ↥(interfacePerturbedContactFaces U s' (auxiliaryReference (U.sectorEquiv s')))),
      q.val = auxiliaryLiftFirst_contactFaceShift U s s' hp u p.val →
      auxiliaryLiftFirstReferenceTileRebase (U.sectorEquiv.apply_symm_apply S')
        (auxiliaryContactReferenceTile U s' q) =
        canonicalTileTranslation n a b v (auxiliaryLiftFirstReferenceTileRebase
          (U.sectorEquiv.apply_symm_apply S) (auxiliaryContactReferenceTile U s p)) := by
  intro S S' s s' hp p q hqp
  let X := U.sectorEquiv s
  let Y := U.sectorEquiv s'
  let hx : X = S := U.sectorEquiv.apply_symm_apply S
  let hy : Y = S' := U.sectorEquiv.apply_symm_apply S'
  let b₀ := InterfaceCylinderPlaquette.liftOne X (U.auxiliaryPlaquetteEquiv s p.val)
  let b₁ := interfaceTranslateBond u b₀
  have hσ : physicalInterfaceCubeTranslate u (auxiliaryReference X) = auxiliaryReference Y := by
    rw [hx, hy]
    exact href
  have hX : IsSurfacePlaquette (auxiliaryReference X) b₀.1 b₀.2 :=
    sourceSurface_of_referenceContact U s p
  have hY : IsSurfacePlaquette (auxiliaryReference Y) b₁.1 b₁.2 := by
    rw [← hσ]
    change auxiliaryReference X (b₀.1 + u - u) = true ∧
      auxiliaryReference X (b₀.1 + u + TiltedIsing.unitVec b₀.2 - u) = false
    rwa [add_sub_cancel_right, add_right_comm b₀.1 u, add_sub_cancel_right]
  have hpr : interfaceCylinderPlaquetteProjection X b₀ = U.auxiliaryPlaquetteEquiv s p.val :=
    interfaceCylinderPlaquetteProjection_liftOne _ _
  have hqr : U.auxiliaryPlaquetteEquiv s' q.val = interfaceCylinderPlaquetteProjection Y b₁ := by
    apply (U.auxiliaryPlaquetteEquiv s').symm.injective
    change (U.auxiliaryPlaquetteEquiv s').symm (U.auxiliaryPlaquetteEquiv s' q.val) =
      (U.auxiliaryPlaquetteEquiv s').symm
        (interfaceCylinderPlaquetteProjection (U.sectorEquiv s') (interfaceTranslateBond u b₀))
    rw [Equiv.symm_apply_apply, hqp, ← auxiliaryLiftFirst_contactFaceShift_bond U s s' hp u b₀,
      hpr, Equiv.symm_apply_apply]
  have hA := auxiliaryContactReferenceTile_eq_projectPeriodicTile U s b₀.1 b₀.2 hX p hpr.symm
  have hB := auxiliaryContactReferenceTile_eq_projectPeriodicTile U s' b₁.1 b₁.2 hY q hqr
  dsimp only at hA hB
  rw [hA, hB, auxiliaryLiftFirstReferenceTileRebase_project (U.sectorEquiv.apply_symm_apply S),
    auxiliaryLiftFirstReferenceTileRebase_project (U.sectorEquiv.apply_symm_apply S')]
  change projectPeriodicTile n a b (plaquetteEdge (b₀.1 + u) b₀.2) =
    canonicalTileTranslation n a b v (projectPeriodicTile n a b (plaquetteEdge b₀.1 b₀.2))
  rw [plaquetteEdge_translate, hu]
  exact physicalProjection_translate v _

end
end TiltedIsing.Impl.RG
