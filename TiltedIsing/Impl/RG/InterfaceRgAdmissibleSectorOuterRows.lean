-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRows
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryLowerCover
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryIsolatedMarks
import TiltedIsing.Impl.Interface.InterfacePerturbedCylLowerWindows
import TiltedIsing.Impl.Lozenge.TorusSectorIndex

/-! # Outer walls in the auxiliary matching's torus tile coordinates -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem auxiliaryOuterRow_tile (x : Square) (a : ℤ) (w : Fin 2) (m k : ℕ) :
    let j := sosAxisUnrotateDirection 0 (verticalWallNormal w)
    let c : Cube := (a, x.1, x.2)
    (⟨(plaquetteEdge c j).1.1, j, 0, m⟩ : StraightRow).tile k =
      plaquetteEdge (a + (k : ℤ), x.1, x.2) j := by
  intro j c
  fin_cases w <;> ext <;>
    simp [c, j, verticalWallNormal, sosAxisUnrotateDirection, StraightRow.tile, rowStep,
      plaquetteEdge, blackVertex, whiteVertex, honeycombNeighborCoord, diagProj] <;> ring

/-- An outer wall is a complete straight row in the matching reference,
with its full length preserved when read on the auxiliary torus. Its contact
orbits are listed in increasing order along the active outer direction
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_outerWall_tile_row {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (d : CylHistoryOuterDefect X.history.lower) (x : Square) (w : Fin 2) :
    let S := U.sectorEquiv s
    let φ := axisRotatedConfig 0 (auxiliaryReference S)
    let m := (verticalWallRow φ x w).length
    let a := TiltedIsing.columnHeight φ x - (m : ℤ)
    ∃ J : StraightRow, J.length = m ∧
      ∃ f : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s (auxiliaryReference S)),
        (∀ k, U.auxiliaryPlaquetteEquiv s (f k).val =
          interfaceCylinderPlaquetteProjection S
            ((a + (k.val : ℤ), x.1, x.2), sosAxisUnrotateDirection 0 (verticalWallNormal w))) ∧
        ∀ k, auxiliaryContactReferenceTile U s (f k) =
          projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile k.val) := by
  intro S φ m a
  let j := sosAxisUnrotateDirection 0 (verticalWallNormal w)
  let c : Cube := (a, x.1, x.2)
  let J : StraightRow := ⟨(plaquetteEdge c j).1.1, j, 0, m⟩
  refine ⟨J, rfl, ?_⟩
  have hactive : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hd : d.val ∈ X.history.lower.outerDefects := d.property
    simp only [(auxiliaryHistory_inactiveDefects X).1 hz, Finset.notMem_empty] at hd
  have hc (k : Fin J.length) : IsSurfacePlaquette (auxiliaryReference S)
      (a + (k.val : ℤ), x.1, x.2) j := by
    let P' := cylRot 0 (auxiliaryPeriodMap S)
    let z := a + (k.val : ℤ)
    let b : OrientedReferenceFace := (((x.1, x.2, z), verticalWallNormal w), true)
    have hread := auxiliaryHistory_outerFaceIndex_eq_row_or_dot X d x (verticalWallNormal w)
      (cylOrientedFace P' b)
    dsimp only at hread
    have hk : k.val < m := k.isLt
    let l := m - 1 - k.val
    have hl : l < m := by dsimp [l]; omega
    have he : z = TiltedIsing.columnHeight φ x - 1 - (l : ℤ) := by dsimp [l, z, a]; omega
    have h := (hread.mpr (Or.inr ⟨w, rfl, l, hl, by simp only [b, he, φ, P', S]⟩)).1
    have hp := (cylOrientedFace_mem_cylFaces_iff
      (cylPeriodic_rot (i := 0) (auxiliaryReference_periodic S)) b).mp h
    have h' : IsSurfacePlaquette φ (x.1, x.2, z) (verticalWallNormal w) := by
      change φ (x.1, x.2, z) ≠ φ ((x.1, x.2, z) + TiltedIsing.unitVec (verticalWallNormal w)) ∧
        φ (x.1, x.2, z) = true at hp
      refine ⟨hp.2, ?_⟩
      cases hh : φ ((x.1, x.2, z) + TiltedIsing.unitVec (verticalWallNormal w))
      · rfl
      · exact (hp.1 (hp.2.trans hh.symm)).elim
    dsimp only [φ, IsSurfacePlaquette, axisRotatedConfig] at h'
    rw [axisUnrotateCube_step] at h'
    exact h'
  let g (k : Fin J.length) := (U.auxiliaryPlaquetteEquiv s).symm
    (interfaceCylinderPlaquetteProjection S ((a + (k.val : ℤ), x.1, x.2), j))
  have hg (k : Fin J.length) :
      g k ∈ interfacePerturbedContactFaces U s (auxiliaryReference S) := by
    apply (auxiliaryContactFace_equiv_mem U s _ (auxiliaryReference_plaquettes_finite S) (g k)).mpr
    rw [show U.auxiliaryPlaquetteEquiv s (g k) = _ from Equiv.apply_symm_apply _ _]
    exact Set.mem_image_of_mem _ (by simp [(hc k).1, (hc k).2])
  let f (k : Fin J.length) : ↥(interfacePerturbedContactFaces U s (auxiliaryReference S)) := ⟨g k, hg k⟩
  have hf (k : Fin J.length) : U.auxiliaryPlaquetteEquiv s (f k).val =
      interfaceCylinderPlaquetteProjection S ((a + (k.val : ℤ), x.1, x.2), j) :=
    Equiv.apply_symm_apply _ _
  refine ⟨⟨f, ?_⟩, hf, ?_⟩
  · intro k l hkl
    have hi := matchingSectorFiber_injective S.n S.Θ₁ S.Θ₂ S.matching 0 hactive c
    have h (k : Fin J.length) :
        c + (k.val : ℤ) • TiltedIsing.unitVec 0 = (a + (k.val : ℤ), x.1, x.2) := by
      ext <;> simp [c, TiltedIsing.unitVec]
    have he := congrArg Prod.snd (congrArg (fun z => U.auxiliaryPlaquetteEquiv s z.val) hkl)
    rw [hf, hf] at he
    change (QuotientAddGroup.mk (a + (k.val : ℤ), x.1, x.2) : Cube ⧸ S.periodLattice) =
      QuotientAddGroup.mk (a + (l.val : ℤ), x.1, x.2) at he
    apply Fin.ext
    exact_mod_cast hi (by simpa only [h] using he : (QuotientAddGroup.mk
      (c + (k.val : ℤ) • TiltedIsing.unitVec 0) : Cube ⧸ S.periodLattice) =
      QuotientAddGroup.mk (c + (l.val : ℤ) • TiltedIsing.unitVec 0))
  · intro k
    change auxiliaryContactReferenceTile U s (f k) =
      projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile k.val)
    exact (auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ (hc k) (f k) (hf k)).trans
      (congrArg (projectPeriodicTile S.n S.Θ₁ S.Θ₂)
        (auxiliaryOuterRow_tile x a w m k.val).symm)

end
end TiltedIsing.Impl.RG
