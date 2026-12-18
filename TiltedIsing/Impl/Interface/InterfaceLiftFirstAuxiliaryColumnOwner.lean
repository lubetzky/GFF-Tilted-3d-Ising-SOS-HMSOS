-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryWindows
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent
import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths

/-! # Physical-column owners for the revised lower components

See the proof of Lemma 3.18 [`lem:sos-column-component`]. The endpoint of the actual changed vertical
interval supplies a supported column in a single lifted collar.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

/-- One inverse horizontal sorting step of graph surfaces: all changed cubes over
one physical column lie in a single actual defect. Its reference footprint contains
the horizontal face at the reference height (the proof of Lemma 3.18 [`lem:sos-column-component`]). -/
private theorem liftFirst_graph_patch_column_displacement (i : Fin 3)
    (hi : i = 0 ∨ i = 1) (σ τ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ)
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (hpatch : σ = combineCylAxisDefectFamily P i τ F hF) (z : Square)
    (hne : TiltedIsing.columnHeight σ z ≠ TiltedIsing.columnHeight τ z) :
    ∃ d ∈ F,
      (∀ k, σ (z.1, z.2, k) ≠ τ (z.1, z.2, k) →
        axisPlanePoint i (z.1, z.2, k) ∈ cylAxisSupportLift P i d.support) ∧
      columnReferenceFace τ z ∈ cylLiftFirstFaces P i τ d.support := by
  let a := min (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z)
  let b := max (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z)
  have hab : a < b := by dsimp [a, b]; omega
  obtain ⟨d, hd, hdk⟩ := cyl_separated_family_interval_one_member F hF
    (fun k => axisPlanePoint i (z.1, z.2, k)) a b hab (by
      intro k
      rcases hi with rfl | rfl <;>
        simp [axisPlanePoint, SqStarAdj, Prod.ext_iff]) (by
      intro k hak hkb
      apply cyl_patch_changed_spin_support F hF
      rw [← hpatch]
      exact (graph_spin_ne_iff_interval σ τ hσ hτ z k).mpr ⟨hak, hkb⟩)
  refine ⟨d, hd, ?_, ?_⟩
  · intro k hk
    have hk' := (graph_spin_ne_iff_interval σ τ hσ hτ z k).mp hk
    exact hdk k hk'.1 hk'.2
  · let k := if TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight τ z
      then TiltedIsing.columnHeight τ z - 1 else TiltedIsing.columnHeight τ z
    have hk : a ≤ k ∧ k < b := by dsimp [a, b, k]; split <;> omega
    let q := columnReferenceFace τ z
    let x := axisPlanePoint i (z.1, z.2, k)
    have hx : x ∈ cylAxisSupportLift P i d.support := hdk k hk.1 hk.2
    have hits : axisPlanePoint i q.1.1 ∈ ({x} : Set Square) ∨
        axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ ({x} : Set Square) := by
      by_cases h : TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight τ z
      · left
        simp [q, x, k, if_pos h, columnReferenceFace]
      · right
        simp [q, x, k, if_neg h, columnReferenceFace, TiltedIsing.unitVec]
    have hcols := axisBondColumns_mem_nbhd2 i {x} q.1 hits
    exact Set.mem_iUnion₂.mpr ⟨x, hx, cylLiftFirst_singletonFootprint_subset i τ hx
      ⟨columnReferenceFace_mem τ hτ z, hcols.1, hcols.2⟩⟩

variable {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}

/-- Every actual defect changing a column carries the original horizontal face,
including when the outer and inner displacements cancel (the proof of Lemma 3.18 [`lem:sos-column-component`]). -/
theorem cylLiftFirstHistoryDefectChangesColumn_face_mem (h : CylTwoStepHistory P φ hφ)
    (hgφ : IsGraphConfiguration φ)
    (z : Square) (d : CylHistoryDefect h) (hd : cylHistoryDefectChangesColumn h z d) :
    columnReferenceFace φ z ∈ cylLiftFirstHistoryAssignedFootprint h d := by
  have hgH := h.intermediateHmsos.1
  cases d with
  | inl a =>
    obtain ⟨k, hk⟩ := hd
    have hp := cyl_patch_changed_spin_of_member h.outerDefects h.outerSeparated a.val a.property _ hk
    rw [← h.intermediateIsPatch] at hp
    have hne : TiltedIsing.columnHeight h.intermediate z ≠ TiltedIsing.columnHeight φ z := by
      intro he
      apply hp
      rw [hgH z k, hgφ z k, he]
    obtain ⟨b, hb, hchange, hqb⟩ := liftFirst_graph_patch_column_displacement 0 (Or.inl rfl)
      h.intermediate φ hgH hgφ h.outerDefects h.outerSeparated h.intermediateIsPatch z hne
    have hab : a.val = b := cyl_patch_column_member_unique h.outerDefects h.outerSeparated
      b hb z (by simpa [← h.intermediateIsPatch] using hchange) a.val a.property ⟨k, hk⟩
    simpa [cylLiftFirstHistoryAssignedFootprint, cylLiftFirstHistoryOuterFootprint, hab] using hqb
  | inr g =>
    obtain ⟨k, hk⟩ := hd
    have hgS := graphConfiguration_of_verticalAntitone h.finalSurface
      (hasFiberEnds_two_of_verticalEnds h.finalPeriodic.2) h.finalSos
    have hp := cyl_patch_changed_spin_of_member h.innerDefects h.innerSeparated g.val g.property _ hk
    rw [← h.finalIsPatch] at hp
    have hne : TiltedIsing.columnHeight h.finalSurface z ≠
        TiltedIsing.columnHeight h.intermediate z := by
      intro he
      apply hp
      rw [hgS z k, hgH z k, he]
    obtain ⟨b, hb, hchange, hqb⟩ := liftFirst_graph_patch_column_displacement 1 (Or.inr rfl)
      h.finalSurface h.intermediate hgS hgH h.innerDefects h.innerSeparated h.finalIsPatch z hne
    have hgb : g.val = b := cyl_patch_column_member_unique h.innerDefects h.innerSeparated
      b hb z (by simpa [← h.finalIsPatch] using hchange) g.val g.property ⟨k, hk⟩
    have hqH : columnReferenceFace h.intermediate z ∈ cylLiftFirstHistoryInnerFootprint h g := by
      simpa [cylLiftFirstHistoryInnerFootprint, hgb] using hqb
    apply Set.mem_iUnion₂.mpr
    refine ⟨columnReferenceFace h.intermediate z, hqH, ?_⟩
    by_cases he : TiltedIsing.columnHeight h.intermediate z = TiltedIsing.columnHeight φ z
    · have hface : columnReferenceFace h.intermediate z = columnReferenceFace φ z := by
        simp [columnReferenceFace, he]
      exact Or.inl ⟨hface.symm, columnReferenceFace_mem h.intermediate hgH z,
        (columnReferenceFace_mem_iff h.intermediate φ hgφ z).mpr he⟩
    · obtain ⟨a, ha, hchange, hqa⟩ := liftFirst_graph_patch_column_displacement 0 (Or.inl rfl)
        h.intermediate φ hgH hgφ h.outerDefects h.outerSeparated h.intermediateIsPatch z he
      have hcreated := cyl_graph_patch_displaced_face_created 0 h.intermediate φ hgH hgφ
        h.outerDefects h.outerSeparated h.intermediateIsPatch z he a ha hchange
      exact Or.inr ⟨⟨a, ha⟩, hcreated, hqa⟩

end TiltedIsing.Impl.Interface
