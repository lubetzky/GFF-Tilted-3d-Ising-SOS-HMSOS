-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ColumnDisplacement

/-! # A common component for changes on a physical column

The carrier of the proof of Lemma 3.18 [`lem:sos-column-component`]. This proof uses separation of supports,
not any unproved connectedness assertion about the lifted footprints.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- A defect changes the physical column if its own retained configuration
changes a spin there, relative to its actual one-step reference (Lemma 3.18 [`lem:sos-column-component`]). -/
def historyDefectChangesColumn {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (z : Square) : HistoryDefect h → Prop :=
  Sum.elim
    (fun a => ∃ k : ℤ, a.val.configuration (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k))
    (fun g => ∃ k : ℤ, g.val.configuration (z.1, z.2, k) ≠ h.intermediate (z.1, z.2, k))

/-- In a separated patch, a member's changed spin is a changed spin of the patch. -/
theorem patch_changed_spin_of_member {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (hd : d ∈ F) (c : Cube)
    (hc : d.configuration c ≠ τ c) :
    combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF c ≠ τ c := by
  have hmem := d.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ c hc
  rwa [combineAxisDefectFamily_eq_on_support F hF d hd c hmem]

/-- If all changed cubes on a column lie in one support, every defect
changing that column is that member of the separated family. -/
theorem patch_column_member_unique {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (hd : d ∈ F) (z : Square)
    (hall : ∀ k, combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF (z.1, z.2, k) ≠ τ (z.1, z.2, k) →
      axisPlanePoint i (z.1, z.2, k) ∈ axisSupportLift i d.support)
    (e : AxisTorusDefect n Θ₁ Θ₂ i τ) (he : e ∈ F)
    (hchange : ∃ k : ℤ, e.configuration (z.1, z.2, k) ≠ τ (z.1, z.2, k)) : e = d := by
  obtain ⟨k, hk⟩ := hchange
  have hkd := hall k (patch_changed_spin_of_member F hF e he _ hk)
  have hke := e.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ _ hk
  by_contra hne
  exact hF e he d hd hne _ hke _ hkd (Or.inl rfl)

/-- Horizontal faces of graph surfaces agree exactly when their heights agree. -/
theorem columnReferenceFace_mem_iff (σ τ : Cube → Bool) (hτ : IsGraphConfiguration τ)
    (z : Square) : columnReferenceFace σ z ∈ orientedReferenceFaces τ ↔
      TiltedIsing.columnHeight σ z = TiltedIsing.columnHeight τ z := by
  have he : (z.1, z.2, TiltedIsing.columnHeight σ z - 1) + TiltedIsing.unitVec 2 =
      (z.1, z.2, TiltedIsing.columnHeight σ z) := by simp [TiltedIsing.unitVec]
  change (τ (z.1, z.2, TiltedIsing.columnHeight σ z - 1) ≠
    τ ((z.1, z.2, TiltedIsing.columnHeight σ z - 1) + TiltedIsing.unitVec 2) ∧
    τ (z.1, z.2, TiltedIsing.columnHeight σ z - 1) = true) ↔ _
  rw [he, hτ z _, hτ z _]
  simp only [ne_eq, decide_eq_true_eq]
  by_cases ha : TiltedIsing.columnHeight σ z - 1 < TiltedIsing.columnHeight τ z <;>
    by_cases hb : TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight τ z <;>
    simp [ha, hb] <;> omega

/-- The new horizontal face at a displaced graph height is created by the
same member that carries the whole vertical displacement (the proof of Lemma 3.18 [`lem:sos-column-component`]). -/
theorem graph_patch_displaced_face_created {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (σ τ : Cube → Bool) (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (hpatch : σ = combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF)
    (z : Square) (hne : TiltedIsing.columnHeight σ z ≠ TiltedIsing.columnHeight τ z)
    (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (hd : d ∈ F)
    (hall : ∀ k, σ (z.1, z.2, k) ≠ τ (z.1, z.2, k) →
      axisPlanePoint i (z.1, z.2, k) ∈ axisSupportLift i d.support) :
    columnReferenceFace σ z ∈ axisDefectAddedFaces d := by
  have hnot : columnReferenceFace σ z ∉ orientedReferenceFaces τ :=
    fun h => hne ((columnReferenceFace_mem_iff σ τ hτ z).mp h)
  have ht : axisPlanePoint i (columnReferenceFace σ z).1.1 ∈ axisSupportLift i d.support ∨
      axisPlanePoint i ((columnReferenceFace σ z).1.1 +
        TiltedIsing.unitVec (columnReferenceFace σ z).1.2) ∈ axisSupportLift i d.support := by
    by_cases hlt : TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight τ z
    · apply Or.inr
      have hk := hall (TiltedIsing.columnHeight σ z)
        ((graph_spin_ne_iff_interval σ τ hσ hτ z _).mpr (by omega))
      simpa [columnReferenceFace, TiltedIsing.unitVec] using hk
    · apply Or.inl
      exact hall (TiltedIsing.columnHeight σ z - 1)
        ((graph_spin_ne_iff_interval σ τ hσ hτ z _).mpr (by omega))
  refine ⟨?_, hnot⟩
  apply (combineAxisDefectFamily_face_congr F hF d hd _ ht).mp
  rw [← hpatch]
  exact columnReferenceFace_mem σ hσ z

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Defects sharing a reference face are in the same overlap component. -/
theorem history_same_component_of_common_face (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (a b : HistoryDefect h) (q : OrientedReferenceFace)
    (ha : q ∈ historyAssignedFootprint h a) (hb : q ∈ historyAssignedFootprint h b) :
    (historyOverlapGraph h).connectedComponentMk a =
      (historyOverlapGraph h).connectedComponentMk b := by
  by_cases he : a = b
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.sound
      ((show (historyOverlapGraph h).Adj a b from ⟨he, q, ha, hb⟩).reachable)

/-- A defect's assigned footprint belongs to its actual overlap component. -/
theorem historyAssignedFootprint_subset_component (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : HistoryDefect h) : historyAssignedFootprint h d ⊆
      historyFootprint h ((historyOverlapGraph h).connectedComponentMk d) := by
  intro q hq
  exact Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩

/-- Every actual defect changing a column carries the original horizontal face,
including when the outer and inner displacements cancel (the proof of Lemma 3.18 [`lem:sos-column-component`]). -/
theorem historyDefectChangesColumn_face_mem (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (z : Square) (d : HistoryDefect h) (hd : historyDefectChangesColumn h z d) :
    columnReferenceFace φ.1 z ∈ historyAssignedFootprint h d := by
  obtain ⟨M, hM⟩ := φ.property
  have hgφ := graphConfiguration_of_verticalAntitone φ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM 2) hφ.2.2
  have hgH := h.intermediateHmsos.1
  cases d with
  | inl a =>
    obtain ⟨k, hk⟩ := hd
    have hp := patch_changed_spin_of_member h.outerDefects h.outerSeparated a.val a.property _ hk
    rw [← h.intermediateIsPatch] at hp
    have hne : TiltedIsing.columnHeight h.intermediate z ≠ TiltedIsing.columnHeight φ.1 z := by
      intro he
      apply hp
      rw [hgH z k, hgφ z k, he]
    obtain ⟨_, b, hb, hqb⟩ := sosColumnComponent_outerDisplacement h z hne
    have hab : a.val = b.val := patch_column_member_unique h.outerDefects h.outerSeparated
      b.val b.property z (by simpa [← h.intermediateIsPatch] using hb) a.val a.property ⟨k, hk⟩
    have he : a = b := Subtype.ext hab
    simpa [historyAssignedFootprint, he] using hqb
  | inr g =>
    obtain ⟨k, hk⟩ := hd
    obtain ⟨N, hN⟩ := h.finalPeriodic
    have hgS := graphConfiguration_of_verticalAntitone h.finalSurface
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N h.finalSurface hN 2) h.finalSos
    have hp := patch_changed_spin_of_member h.innerDefects h.innerSeparated g.val g.property _ hk
    rw [← h.finalIsPatch] at hp
    have hne : TiltedIsing.columnHeight h.finalSurface z ≠
        TiltedIsing.columnHeight h.intermediate z := by
      intro he
      apply hp
      rw [hgS z k, hgH z k, he]
    obtain ⟨b, hb, hchange, hqb⟩ := graph_patch_column_displacement 1 (Or.inr rfl)
      h.finalSurface h.intermediate hgS hgH h.innerDefects h.innerSeparated h.finalIsPatch z hne
    have hgb : g.val = b := patch_column_member_unique h.innerDefects h.innerSeparated
      b hb z (by simpa [← h.finalIsPatch] using hchange) g.val g.property ⟨k, hk⟩
    have hqH : columnReferenceFace h.intermediate z ∈ historyInnerFootprint h g := by
      simpa [historyInnerFootprint, hgb] using hqb
    apply Set.mem_iUnion₂.mpr
    refine ⟨columnReferenceFace h.intermediate z, hqH, ?_⟩
    by_cases he : TiltedIsing.columnHeight h.intermediate z = TiltedIsing.columnHeight φ.1 z
    · have hface : columnReferenceFace h.intermediate z = columnReferenceFace φ.1 z := by
        simp [columnReferenceFace, he]
      exact Or.inl ⟨hface.symm, columnReferenceFace_mem h.intermediate hgH z,
        (columnReferenceFace_mem_iff h.intermediate φ.1 hgφ z).mpr he⟩
    · obtain ⟨_, a, ha, hqa⟩ := sosColumnComponent_outerDisplacement h z he
      have hcreated := graph_patch_displaced_face_created 0 h.intermediate φ.1 hgH hgφ
        h.outerDefects h.outerSeparated h.intermediateIsPatch z he a.val a.property ha
      exact Or.inr ⟨a, hcreated, hqa⟩

/-- A changed spin of a family patch has an actual changing family member. -/
theorem patch_changed_spin_member {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) (hF : AxisDefectFamilySeparated F)
    (c : Cube) (hc : combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF c ≠ τ c) :
    ∃ d ∈ F, d.configuration c ≠ τ c := by
  obtain ⟨d, hd, hcd⟩ := patch_changed_spin_support F hF c hc
  exact ⟨d, hd, by rwa [combineAxisDefectFamily_eq_on_support F hF d hd c hcd] at hc⟩

/-- Lemma 3.18 [`lem:sos-column-component`]: all changes on a vertical
column belong to one base history component containing the reference face. -/
theorem sosColumnComponent (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square)
    (hchange : (∃ k : ℤ, h.intermediate (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)) ∨
      (∃ k : ℤ, h.finalSurface (z.1, z.2, k) ≠ h.intermediate (z.1, z.2, k))) :
    ∃! C : (historyOverlapGraph h).ConnectedComponent,
      columnReferenceFace φ.1 z ∈ historyFootprint h C ∧
      ∀ d : HistoryDefect h, historyDefectChangesColumn h z d → d ∈ C.supp := by
  obtain ⟨d, hd⟩ : ∃ d : HistoryDefect h, historyDefectChangesColumn h z d := by
    rcases hchange with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [h.intermediateIsPatch] at hk
      obtain ⟨a, ha, hka⟩ := patch_changed_spin_member h.outerDefects h.outerSeparated _ hk
      exact ⟨Sum.inl ⟨a, ha⟩, k, hka⟩
    · rw [h.finalIsPatch] at hk
      obtain ⟨g, hg, hkg⟩ := patch_changed_spin_member h.innerDefects h.innerSeparated _ hk
      exact ⟨Sum.inr ⟨g, hg⟩, k, hkg⟩
  let C := (historyOverlapGraph h).connectedComponentMk d
  have hqd := historyDefectChangesColumn_face_mem h z d hd
  refine ⟨C, ⟨historyAssignedFootprint_subset_component h d hqd, ?_⟩, ?_⟩
  · intro e he
    apply (SimpleGraph.ConnectedComponent.mem_supp_iff C e).mpr
    exact history_same_component_of_common_face h e d _
      (historyDefectChangesColumn_face_mem h z e he) hqd
  · intro D hD
    exact ((SimpleGraph.ConnectedComponent.mem_supp_iff D d).mp (hD.2 d hd)).symm

end TiltedIsing.Impl.Interface

/-!
## `lem:sos-column-component`

```lean
theorem sosColumnComponent (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square)
    (hchange : (∃ k : ℤ, h.intermediate (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)) ∨
      (∃ k : ℤ, h.finalSurface (z.1, z.2, k) ≠ h.intermediate (z.1, z.2, k))) :
    ∃! C : (historyOverlapGraph h).ConnectedComponent,
      columnReferenceFace φ.1 z ∈ historyFootprint h C ∧
      ∀ d : HistoryDefect h, historyDefectChangesColumn h z d → d ∈ C.supp
```

* Two-step history and monotone reference: `h`, with `n Θ₁ Θ₂ φ hφ`.
* Vertical column of the reference: `z`.
* Either stage changes a spin: exactly the two existential clauses of `hchange`.
* A single base history component: `∃! C`, in the actual `historyOverlapGraph h`.
* Footprint contains its horizontal reference face: the first conjunct.
* All changes on the column belong to it: the universal clause over `HistoryDefect h`, using `historyDefectChangesColumn`, which compares each actual defect configuration with its own reference.
* Periodic quotient: both defect families use their original direction-specific quotient tori and the proof allows repeated transverse squares. No bound on vertical displacement is used.
* No geometric connectedness or activity estimate is assumed as a proof premise.

-/
