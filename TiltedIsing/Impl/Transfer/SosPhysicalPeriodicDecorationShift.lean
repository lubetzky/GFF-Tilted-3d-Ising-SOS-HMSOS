-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicComponentDecoration
public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicHistoryReadoutShift
import TiltedIsing.Impl.Transfer.SosPhysicalSelectedColumn
import TiltedIsing.Impl.Lozenge.GeometryLatticePattern
import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncodingLower
import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness

/-! # Spatial transport of the selected complete SOS gas decorations -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n a b : ℕ+} {β : ℝ}
  {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
  (B : SosEnlargedCoefficientScales n a b β) (h : twoStepHistory n a b φ hφ)
  (A : (sosEnlargedOverlapGraph B h).ConnectedComponent)

private theorem selectedComponent_unchanged_off_column (z : Square)
    (hz : sosLocalityFacePeriodicTile n a b (columnReferenceFace φ.1 z) ∉
      sosEnlargedComponentUnion B h A) (k : ℤ) :
    let H := (sosPeriodicComponentDecoration B h A).2.1
    H.intermediate (z.1,z.2,k) = φ.1 (z.1,z.2,k) ∧
      H.finalSurface (z.1,z.2,k) = φ.1 (z.1,z.2,k) := by
  let keep := fun C => C ∈ A.supp
  let H := sosSelectedTwoStepHistory h keep
  dsimp only
  have hno (d : HistoryDefect H) : ¬ historyDefectChangesColumn H z d := by
    intro hd
    apply hz
    let C := (historyOverlapGraph H).connectedComponentMk d
    obtain ⟨D, hD⟩ := (sosColumnCarrier_selectedBaseComponentEquiv h keep).surjective C
    have hq := historyAssignedFootprint_subset_component H d
      (historyDefectChangesColumn_face_mem H z d hd)
    change columnReferenceFace φ.1 z ∈ historyFootprint H C at hq
    rw [← hD, sosColumnCarrier_selectedBaseComponentEquiv_footprint] at hq
    apply sosEnlargedComponentUnion_contains_base B h A D.val D.property
    rw [sosSmallLocality_componentTiles_eq_faces]
    exact ⟨_, hq, rfl⟩
  refine ⟨?_, interfaceComponents_historyFinal_eq_reference_of_noColumnChange H z hno k⟩
  change H.intermediate (z.1,z.2,k) = _
  by_contra hne
  rw [H.intermediateIsPatch] at hne
  obtain ⟨d, hd, he⟩ := patch_changed_spin_member H.outerDefects H.outerSeparated _ hne
  exact hno (.inl ⟨d,hd⟩) ⟨k, he⟩

private theorem selectedComponent_column_values (z : Square) (k : ℤ) :
    let H := (sosPeriodicComponentDecoration B h A).2.1
    let c : Cube := (z.1,z.2,k)
    (H.intermediate c, H.finalSurface c) =
      if sosLocalityFacePeriodicTile n a b (columnReferenceFace φ.1 z) ∈
          sosEnlargedComponentUnion B h A then
        (h.intermediate c, h.finalSurface c)
      else (φ.1 c, φ.1 c) := by
  dsimp only
  split
  · rename_i hz
    exact Prod.ext (sosSelectedEnlargedHistory_spins_eq_of_columnTile B h A z hz k).1
      (sosSelectedEnlargedHistory_spins_eq_of_columnTile B h A z hz k).2
  · rename_i hz
    exact Prod.ext (selectedComponent_unchanged_off_column B h A z hz k).1
      (selectedComponent_unchanged_off_column B h A z hz k).2

private theorem columnReferenceFace_shift (v : Cube) (z : Square)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1) :
    columnReferenceFace (sosLocalitySurfaceShift v φ).1 z =
      (sosLocalityFaceShift v).symm (columnReferenceFace φ.1 (z + (v.1,v.2.1))) := by
  have hw := latticeShiftReference_column v (planarHistory_reference φ hφ) z
  change TiltedIsing.columnHeight (sosLocalitySurfaceShift v φ).1 z =
    TiltedIsing.columnHeight φ.1 (z + (v.1,v.2.1)) - v.2.2 at hw
  simp [columnReferenceFace, sosLocalityFaceShift, hw, Prod.add_def, Prod.sub_def]
  omega

private theorem faceTile_shift (v : Cube) (q : OrientedReferenceFace) :
    sosLocalityFacePeriodicTile n a b ((sosLocalityFaceShift v).symm q) =
      sosPeriodicTileTranslate n a b (-diagProj v) (sosLocalityFacePeriodicTile n a b q) := by
  unfold sosLocalityFacePeriodicTile
  rw [sosPeriodicTileTranslate_project]
  exact congrArg (projectPeriodicTile n a b) (translatedEdge_plaquette v q.1.1 q.1.2)

/-- The component history used as an actual gas decoration commutes
with spatial translation on the same common reference lift. -/
theorem sosPeriodicComponentDecoration_history_shift (v : Cube) :
    let e := sosPeriodicEnlargedHistoryGraphShift B v h
    let A' := e.connectedComponentEquiv A
    (sosPeriodicComponentDecoration B (sosLocalityHistoryShift v h) A').2.1 =
      sosLocalityHistoryShift v (sosPeriodicComponentDecoration B h A).2.1 := by
  intro e A'
  let h' := sosLocalityHistoryShift v h
  let H := (sosPeriodicComponentDecoration B h A).2.1
  let H' := (sosPeriodicComponentDecoration B h' A').2.1
  have hpair (c : Cube) :
      (H'.intermediate c, H'.finalSurface c) =
        (H.intermediate (c+v), H.finalSurface (c+v)) := by
    rcases c with ⟨x,y,k⟩
    have ht := selectedComponent_column_values B h A ((x,y) + (v.1,v.2.1)) (k+v.2.2)
    have ht' := selectedComponent_column_values B h' A' (x,y) k
    rw [columnReferenceFace_shift v (x,y) φ hφ, faceTile_shift] at ht'
    have hcond :
        sosPeriodicTileTranslate n a b (-diagProj v)
            (sosLocalityFacePeriodicTile n a b (columnReferenceFace φ.1 ((x,y)+(v.1,v.2.1)))) ∈
          sosEnlargedComponentUnion B h' A' ↔
        sosLocalityFacePeriodicTile n a b (columnReferenceFace φ.1 ((x,y)+(v.1,v.2.1))) ∈
          sosEnlargedComponentUnion B h A := by
      have he := sosPeriodicReconstructionPattern_shift B v h A
      simpa only [sosReconstructionPattern, Set.Finite.mem_toFinset, Finset.mem_image,
        (sosPeriodicTileTranslate n a b (-diagProj v)).injective.eq_iff, exists_eq_right] using
        Iff.of_eq (congrArg (fun S : Finset (PeriodicTile n a b) =>
          sosPeriodicTileTranslate n a b (-diagProj v)
            (sosLocalityFacePeriodicTile n a b (columnReferenceFace φ.1 ((x,y)+(v.1,v.2.1)))) ∈ S) he)
    by_cases hp : sosLocalityFacePeriodicTile n a b
        (columnReferenceFace φ.1 ((x,y)+(v.1,v.2.1))) ∈ sosEnlargedComponentUnion B h A
    · simp only [hp, ite_true] at ht
      simp only [hcond.mpr hp, ite_true] at ht'
      exact ht'.trans ht.symm
    · simp only [hp, ite_false] at ht
      simp only [mt hcond.mp hp, ite_false] at ht'
      exact ht'.trans ht.symm
  apply sosSmallLocality_history_eq_of_surfaces_eq
  · funext c
    change H'.intermediate c = H.intermediate (c+v)
    exact congrArg (fun p : Bool × Bool => p.1) (hpair c)
  · funext c
    change H'.finalSurface c = H.finalSurface (c+v)
    exact congrArg (fun p : Bool × Bool => p.2) (hpair c)

end
end TiltedIsing.Impl.Transfer
end
