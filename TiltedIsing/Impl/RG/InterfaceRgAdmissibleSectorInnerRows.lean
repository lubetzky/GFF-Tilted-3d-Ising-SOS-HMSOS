-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRows
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInnerRows
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryIsolatedMarks
import TiltedIsing.Impl.Lozenge.TorusSectorIndex

/-! # Retained inner rows in the auxiliary matching's torus tile coordinates -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem innerWallRow_tile (x : Square) (a : ℤ) (w : Fin 2) (m k : ℕ) :
    let j := sosAxisUnrotateDirection 1 (verticalWallNormal w)
    let c : Cube := (x.1, a, x.2)
    (⟨(plaquetteEdge c j).1.1, j, w, m⟩ : StraightRow).tile k =
      plaquetteEdge (x.1, a + (k : ℤ), x.2) j := by
  intro j c
  fin_cases w <;> ext <;>
    simp [c, j, verticalWallNormal, sosAxisUnrotateDirection, StraightRow.tile, rowStep,
      plaquetteEdge, blackVertex, whiteVertex, honeycombNeighborCoord, diagProj] <;> ring

/-- Each actual retained inner wall incidence is a projected straight
lozenge row. If the collar excludes an endpoint, the row has length zero.
Reading the surviving levels into the auxiliary matching preserves the
full row length (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_innerWall_tile_row {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (d : CylHistoryInnerDefect X.history.lower) (x : Square) (w : Fin 2) :
    let S := U.sectorEquiv s
    let N := nbhd2 (cylAxisSupportLift (auxiliaryPeriodMap S) 1 d.val.support)
    let φ := axisRotatedConfig 1 (auxiliaryReference S)
    let H := axisRotatedConfig 1 X.history.lower.intermediate
    let y := verticalNeighbor x w
    let a := max (TiltedIsing.columnHeight φ y) (TiltedIsing.columnHeight H y)
    let b := min (TiltedIsing.columnHeight φ x) (TiltedIsing.columnHeight H x)
    ∃ J : StraightRow,
      J.length = (if x ∈ N ∧ y ∈ N then (b - a).toNat else 0) ∧
      ∃ f : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s (auxiliaryReference S)),
        (∀ k, U.auxiliaryPlaquetteEquiv s (f k).val =
          interfaceCylinderPlaquetteProjection S
            ((x.1, a + (k.val : ℤ), x.2), sosAxisUnrotateDirection 1 (verticalWallNormal w))) ∧
        ∀ k, auxiliaryContactReferenceTile U s (f k) =
          projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile k.val) := by
  intro S N φ H y a b
  let j := sosAxisUnrotateDirection 1 (verticalWallNormal w)
  let c : Cube := (x.1, a, x.2)
  let J : StraightRow :=
    ⟨(plaquetteEdge c j).1.1, j, w, if x ∈ N ∧ y ∈ N then (b - a).toNat else 0⟩
  refine ⟨J, rfl, ?_⟩
  have hactive : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hd : d.val ∈ X.history.lower.innerDefects := d.property
    simp only [(auxiliaryHistory_inactiveDefects X).2 hz, Finset.notMem_empty] at hd
  have hlevels (k : Fin J.length) : x ∈ N ∧ y ∈ N ∧ a ≤ a + k.val ∧ a + k.val < b := by
    have hk := k.isLt
    dsimp only [J] at hk
    split_ifs at hk with hN
    · exact ⟨hN.1, hN.2, by omega, by omega⟩
    · omega
  have hc (k : Fin J.length) : IsSurfacePlaquette (auxiliaryReference S)
      (x.1, a + (k.val : ℤ), x.2) j := by
    have hk := hlevels k
    have hwall := auxiliaryHistory_innerRetainedWall_levels X d x w (a + k.val)
    dsimp only at hwall
    have h := hwall.mpr ⟨hk.1, hk.2.1, Finset.mem_Ico.mpr ⟨hk.2.2.1, hk.2.2.2⟩⟩
    exact (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S) _ h.2).2
  let g (k : Fin J.length) := (U.auxiliaryPlaquetteEquiv s).symm
    (interfaceCylinderPlaquetteProjection S ((x.1, a + (k.val : ℤ), x.2), j))
  have hg (k : Fin J.length) :
      g k ∈ interfacePerturbedContactFaces U s (auxiliaryReference S) := by
    apply (auxiliaryContactFace_equiv_mem U s _ (auxiliaryReference_plaquettes_finite S) (g k)).mpr
    rw [show U.auxiliaryPlaquetteEquiv s (g k) = _ from Equiv.apply_symm_apply _ _]
    exact Set.mem_image_of_mem _ (by simp [(hc k).1, (hc k).2])
  let f (k : Fin J.length) : ↥(interfacePerturbedContactFaces U s (auxiliaryReference S)) := ⟨g k, hg k⟩
  have hf (k : Fin J.length) : U.auxiliaryPlaquetteEquiv s (f k).val =
      interfaceCylinderPlaquetteProjection S ((x.1, a + (k.val : ℤ), x.2), j) :=
    Equiv.apply_symm_apply _ _
  refine ⟨⟨f, ?_⟩, hf, ?_⟩
  · intro k l hkl
    have hi := matchingSectorFiber_injective S.n S.Θ₁ S.Θ₂ S.matching 1 hactive c
    have h (k : Fin J.length) :
        c + (k.val : ℤ) • TiltedIsing.unitVec 1 = (x.1, a + (k.val : ℤ), x.2) := by
      ext <;> simp [c, TiltedIsing.unitVec]
    have he := congrArg Prod.snd (congrArg (fun z => U.auxiliaryPlaquetteEquiv s z.val) hkl)
    rw [hf, hf] at he
    change (QuotientAddGroup.mk (x.1, a + (k.val : ℤ), x.2) : Cube ⧸ S.periodLattice) =
      QuotientAddGroup.mk (x.1, a + (l.val : ℤ), x.2) at he
    apply Fin.ext
    exact_mod_cast hi (by simpa only [h] using he : (QuotientAddGroup.mk
      (c + (k.val : ℤ) • TiltedIsing.unitVec 1) : Cube ⧸ S.periodLattice) =
      QuotientAddGroup.mk (c + (l.val : ℤ) • TiltedIsing.unitVec 1))
  · intro k
    change auxiliaryContactReferenceTile U s (f k) =
      projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile k.val)
    exact (auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ (hc k) (f k) (hf k)).trans
      (congrArg (projectPeriodicTile S.n S.Θ₁ S.Θ₂)
        (innerWallRow_tile x a w J.length k.val).symm)

end
end TiltedIsing.Impl.RG
