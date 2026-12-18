-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Interface.InterfacePerturbedCylVerticalStage
import TiltedIsing.Impl.Interface.ColumnComponent

/-! # A shared reference face for the lower changes on a cylinder column

See the proof of Lemma 3.18 [`lem:sos-column-component`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}
  {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}

/-- A defect changes the physical column if its own retained configuration
changes a spin there, relative to its actual one-step reference (Lemma 3.18 [`lem:sos-column-component`]). -/
def cylHistoryDefectChangesColumn (h : CylTwoStepHistory P φ hφ)
    (z : Square) : CylHistoryDefect h → Prop :=
  Sum.elim
    (fun a => ∃ k : ℤ, a.val.configuration (z.1, z.2, k) ≠ φ (z.1, z.2, k))
    (fun g => ∃ k : ℤ, g.val.configuration (z.1, z.2, k) ≠ h.intermediate (z.1, z.2, k))

/-- A defect's assigned footprint belongs to its actual overlap component. -/
theorem cylHistoryAssignedFootprint_subset_component (h : CylTwoStepHistory P φ hφ)
    (d : CylHistoryDefect h) : cylHistoryAssignedFootprint h d ⊆
      cylHistoryFootprint h ((cylHistoryOverlapGraph h).connectedComponentMk d) := by
  intro q hq
  exact Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩

/-- Every actual defect changing a column carries the original horizontal face,
including when the outer and inner displacements cancel (the proof of Lemma 3.18 [`lem:sos-column-component`]). -/
theorem cylHistoryDefectChangesColumn_face_mem (h : CylTwoStepHistory P φ hφ)
    (hgφ : IsGraphConfiguration φ)
    (z : Square) (d : CylHistoryDefect h) (hd : cylHistoryDefectChangesColumn h z d) :
    columnReferenceFace φ z ∈ cylHistoryAssignedFootprint h d := by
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
    obtain ⟨b, hb, hchange, hqb⟩ := cyl_graph_patch_column_displacement 0 (Or.inl rfl)
      h.intermediate φ hgH hgφ h.outerDefects h.outerSeparated h.intermediateIsPatch z hne
    have hab : a.val = b := cyl_patch_column_member_unique h.outerDefects h.outerSeparated
      b hb z (by simpa [← h.intermediateIsPatch] using hchange) a.val a.property ⟨k, hk⟩
    simpa [cylHistoryAssignedFootprint, cylHistoryOuterFootprint, hab] using hqb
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
    obtain ⟨b, hb, hchange, hqb⟩ := cyl_graph_patch_column_displacement 1 (Or.inr rfl)
      h.finalSurface h.intermediate hgS hgH h.innerDefects h.innerSeparated h.finalIsPatch z hne
    have hgb : g.val = b := cyl_patch_column_member_unique h.innerDefects h.innerSeparated
      b hb z (by simpa [← h.finalIsPatch] using hchange) g.val g.property ⟨k, hk⟩
    have hqH : columnReferenceFace h.intermediate z ∈ cylHistoryInnerFootprint h g := by
      simpa [cylHistoryInnerFootprint, hgb] using hqb
    apply Set.mem_iUnion₂.mpr
    refine ⟨columnReferenceFace h.intermediate z, hqH, ?_⟩
    by_cases he : TiltedIsing.columnHeight h.intermediate z = TiltedIsing.columnHeight φ z
    · have hface : columnReferenceFace h.intermediate z = columnReferenceFace φ z := by
        simp [columnReferenceFace, he]
      exact Or.inl ⟨hface.symm, columnReferenceFace_mem h.intermediate hgH z,
        (columnReferenceFace_mem_iff h.intermediate φ hgφ z).mpr he⟩
    · obtain ⟨a, ha, hchange, hqa⟩ := cyl_graph_patch_column_displacement 0 (Or.inl rfl)
        h.intermediate φ hgH hgφ h.outerDefects h.outerSeparated h.intermediateIsPatch z he
      have hcreated := cyl_graph_patch_displaced_face_created 0 h.intermediate φ hgH hgφ
        h.outerDefects h.outerSeparated h.intermediateIsPatch z he a ha hchange
      exact Or.inr ⟨⟨a, ha⟩, hcreated, hqa⟩

end
end TiltedIsing.Impl.Interface
