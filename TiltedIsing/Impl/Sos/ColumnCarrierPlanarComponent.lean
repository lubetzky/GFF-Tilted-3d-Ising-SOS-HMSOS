-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ColumnCarrierConfinement
public import TiltedIsing.Impl.Sos.PhysicalDisplacements

/-! # A common column component in intrinsic finite planar histories
§6.4 [`sec:sos-physical-limit`]. The proof works on the actual planar defect families;
no realization label or periodic support is added to a history.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- A changed spin of an isolated member is retained by the planar patch. -/
theorem planarColumn_member_change {i : Fin 3} {τ σ : Cube → Bool}
    (F : Finset (SosFinitePlanarDefect i τ))
    (hp : SosFinitePlanarRealizes F σ) (d : SosFinitePlanarDefect i τ)
    (hd : d ∈ F) (c : Cube) (hc : d.1.1 c ≠ τ c) : σ c ≠ τ c := by
  rwa [hp.1 d hd c (axisDefectSupport_of_spin_ne i _ _ c hc)]

/-- A separated planar patch has one member on an entire changed vertical
interval. Its reference footprint contains the horizontal reference face. -/
theorem planarColumn_patch_displacement (i : Fin 3) (hi : i = 0 ∨ i = 1)
    (τ σ : Cube → Bool) (hτ : IsGraphConfiguration τ) (hσ : IsGraphConfiguration σ)
    (F : Finset (SosFinitePlanarDefect i τ)) (hF : SosFinitePlanarSeparated F)
    (hp : SosFinitePlanarRealizes F σ) (z : Square)
    (hne : TiltedIsing.columnHeight σ z ≠ TiltedIsing.columnHeight τ z) :
    ∃ d ∈ F, (∀ k, σ (z.1,z.2,k) = d.1.1 (z.1,z.2,k)) ∧
      columnReferenceFace τ z ∈ axisReferenceFootprint i τ
        (nbhd2 (axisDefectSupport i d.1.1 τ)) := by
  let a := min (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z)
  let b := max (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z)
  have hab : a < b := by dsimp [a,b]; omega
  have hc (k : ℤ) (hk : a ≤ k ∧ k < b) :
      ∃ d ∈ F, axisPlanePoint i (z.1,z.2,k) ∈ axisDefectSupport i d.1.1 τ := by
    by_contra hn
    push_neg at hn
    exact ((graph_spin_ne_iff_interval σ τ hσ hτ z k).mpr hk)
      (hp.2 _ hn)
  obtain ⟨d,hd,hda⟩ := hc a ⟨le_rfl,hab⟩
  have hall : ∀ k, a ≤ k → k < b →
      axisPlanePoint i (z.1,z.2,k) ∈ axisDefectSupport i d.1.1 τ := by
    intro k hk
    induction k,hk using Int.leInduction with
    | base => exact fun _ => hda
    | succ k hk ih =>
      intro hkb
      obtain ⟨e,he,hke⟩ := hc (k+1) ⟨by omega,hkb⟩
      have hed : e = d := by
        by_contra hn
        apply hF d hd e he (Ne.symm hn) _ (ih (by omega)) _ hke
        right
        rcases hi with rfl | rfl <;>
          simp [axisPlanePoint,SqStarAdj,Prod.ext_iff]
      simpa [hed] using hke
  refine ⟨d,hd,?_,columnReferenceFace_mem τ hτ z,?_,?_⟩
  · intro k
    by_cases hs : axisPlanePoint i (z.1,z.2,k) ∈ axisDefectSupport i d.1.1 τ
    · exact hp.1 d hd _ hs
    have hdτ : d.1.1 (z.1,z.2,k) = τ (z.1,z.2,k) := by
      by_contra hn
      exact hs (axisDefectSupport_of_spin_ne i _ _ _ hn)
    rw [hdτ]
    by_contra hn
    have hk := (graph_spin_ne_iff_interval σ τ hσ hτ z k).mp hn
    exact hs (hall k hk.1 hk.2)
  all_goals
    let k := if TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight τ z
      then TiltedIsing.columnHeight τ z - 1 else TiltedIsing.columnHeight τ z
    have hk : a ≤ k ∧ k < b := by dsimp [a,b,k]; split <;> omega
    apply mem_nbhd2_of_sqStarDist_le (hall k hk.1 hk.2)
    rcases hi with rfl | rfl <;>
      simp [columnReferenceFace,axisPlanePoint,TiltedIsing.unitVec,sqStarDist_eq_supDist,k] <;>
      split <;> simp <;> omega

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- All actual defects changing a given column, retaining their stage. -/
def changesColumn (h : SosFinitePlanarHistory φ) (z : Square) : h.Defect → Prop :=
  Sum.elim (fun a => ∃ k : ℤ, a.1.1.1 (z.1,z.2,k) ≠ φ.spin (z.1,z.2,k))
    (fun g => ∃ k : ℤ, g.1.1.1 (z.1,z.2,k) ≠ h.intermediate.1 (z.1,z.2,k))

/-- A member changing the column has its reference horizontal face in its
own complete footprint, without needing a patch comparison. -/
theorem defect_column_face {i : Fin 3} (hi : i = 0 ∨ i = 1)
    {τ : Cube → Bool} (he : HasFiberEnds 2 τ) (ht : AntitoneIn 2 τ)
    (d : SosFinitePlanarDefect i τ) (z : Square)
    (hc : ∃ k : ℤ, d.1.1 (z.1,z.2,k) ≠ τ (z.1,z.2,k)) :
    columnReferenceFace τ z ∈ axisReferenceFootprint i τ
      (nbhd2 (axisDefectSupport i d.1.1 τ)) := by
  have hgτ := sosColumnCarrier_verticalGraph τ he ht
  have hgd := sosColumnCarrier_verticalGraph d.1.1 (planarHistory_state_ends d.1 2 he) d.2.2.1
  have hn := (sosPhysicalDisplacement_ne_zero_iff d.1.1 τ hgd hgτ z).mpr hc
  have hne := sub_ne_zero.mp hn
  let k := if TiltedIsing.columnHeight d.1.1 z < TiltedIsing.columnHeight τ z
    then TiltedIsing.columnHeight τ z - 1 else TiltedIsing.columnHeight τ z
  have hk : d.1.1 (z.1,z.2,k) ≠ τ (z.1,z.2,k) := by
    apply (graph_spin_ne_iff_interval _ _ hgd hgτ z k).mpr
    dsimp [k]; split <;> omega
  have hs := axisDefectSupport_of_spin_ne i _ _ _ hk
  refine ⟨columnReferenceFace_mem τ hgτ z,?_,?_⟩
  all_goals
    apply mem_nbhd2_of_sqStarDist_le hs
    rcases hi with rfl | rfl <;>
      simp [columnReferenceFace,axisPlanePoint,TiltedIsing.unitVec,sqStarDist_eq_supDist,k] <;>
      split <;> simp <;> omega

/-- Every changing planar defect carries the original horizontal face,
including an inner displacement which cancels the outer displacement. -/
theorem changesColumn_face (h : SosFinitePlanarHistory φ) (z : Square)
    (d : h.Defect) (hd : h.changesColumn z d) :
    columnReferenceFace φ.spin z ∈ h.assignedFootprint d := by
  have hgφ := sosColumnCarrier_verticalGraph φ.spin (φ.ends 2) (planarHistory_reference_orders φ).2.2
  have hgH := sosColumnCarrier_verticalGraph h.intermediate.1
    (planarHistory_state_ends h.intermediate 2 (φ.ends 2)) h.spinConstraints.2.2.2.1
  cases d with
  | inl a =>
    exact defect_column_face (Or.inl rfl) (φ.ends 2)
      (planarHistory_reference_orders φ).2.2 a.1 z hd
  | inr g =>
    have hq := defect_column_face (Or.inr rfl)
      (planarHistory_state_ends h.intermediate 2 (φ.ends 2))
      h.spinConstraints.2.2.2.1 g.1 z hd
    refine Set.mem_iUnion₂.mpr ⟨columnReferenceFace h.intermediate.1 z,hq,?_⟩
    by_cases he : TiltedIsing.columnHeight h.intermediate.1 z = TiltedIsing.columnHeight φ.spin z
    · exact Or.inl ⟨by simp [columnReferenceFace,he],
        columnReferenceFace_mem _ hgH z, (columnReferenceFace_mem_iff _ _ hgφ z).mpr he⟩
    obtain ⟨a,ha,hcol,hface⟩ := planarColumn_patch_displacement 0 (Or.inl rfl)
      φ.spin h.intermediate.1 hgφ hgH h.outerDefects h.outerSeparated h.outerPatch z he
    refine Or.inr ⟨a,ha,⟨?_,?_⟩,hface⟩
    · have hm := columnReferenceFace_mem h.intermediate.1 hgH z
      change a.1.1 (z.1,z.2,TiltedIsing.columnHeight h.intermediate.1 z - 1) ≠
        a.1.1 ((z.1,z.2,TiltedIsing.columnHeight h.intermediate.1 z - 1) + TiltedIsing.unitVec 2) ∧
        a.1.1 (z.1,z.2,TiltedIsing.columnHeight h.intermediate.1 z - 1) = true
      have heq (k : ℤ) := hcol k
      have h₀ := hgH z (TiltedIsing.columnHeight h.intermediate.1 z - 1)
      have h₁ := hgH z (TiltedIsing.columnHeight h.intermediate.1 z)
      rw [heq] at h₀ h₁
      simpa [TiltedIsing.unitVec,h₀,h₁] using
        (show true ≠ false ∧ true = true from ⟨Bool.true_ne_false,rfl⟩)
    · exact fun hh => he ((columnReferenceFace_mem_iff _ _ hgφ z).mp hh)

/-- All planar changes on one column belong to exactly one base component
containing the actual original-reference horizontal face. -/
theorem columnComponent (h : SosFinitePlanarHistory φ) (z : Square)
    (hc : sosPhysicalDisplacement₁ φ.spin h.intermediate.1 z ≠ 0 ∨
      sosPhysicalDisplacement₂ h.intermediate.1 h.finalState.1 z ≠ 0) :
    ∃! C : h.overlapGraph.ConnectedComponent,
      columnReferenceFace φ.spin z ∈ h.componentFootprint C ∧
      ∀ d : h.Defect, h.changesColumn z d → d ∈ C.supp := by
  have hgφ := sosColumnCarrier_verticalGraph φ.spin (φ.ends 2) (planarHistory_reference_orders φ).2.2
  have hgH := sosColumnCarrier_verticalGraph h.intermediate.1
    (planarHistory_state_ends h.intermediate 2 (φ.ends 2)) h.spinConstraints.2.2.2.1
  have hgS := sosColumnCarrier_verticalGraph h.finalState.1
    (planarHistory_state_ends h.finalState 2 (φ.ends 2)) h.spinConstraints.2.2.2.2
  obtain ⟨d,hd⟩ : ∃ d : h.Defect, h.changesColumn z d := by
    rcases hc with hc | hc
    · obtain ⟨k,hk⟩ := (sosPhysicalDisplacement_ne_zero_iff _ _ hgH hgφ z).mp hc
      have hex : ∃ a ∈ h.outerDefects, axisPlanePoint 0 (z.1,z.2,k) ∈
          axisDefectSupport 0 a.1.1 φ.spin := by
        by_contra hn; push_neg at hn; exact hk (h.outerPatch.2 _ hn)
      obtain ⟨a,ha,hka⟩ := hex
      exact ⟨.inl ⟨a,ha⟩,k,by rwa [h.outerPatch.1 a ha _ hka] at hk⟩
    · obtain ⟨k,hk⟩ := (sosPhysicalDisplacement_ne_zero_iff _ _ hgS hgH z).mp hc
      have hex : ∃ a ∈ h.innerDefects, axisPlanePoint 1 (z.1,z.2,k) ∈
          axisDefectSupport 1 a.1.1 h.intermediate.1 := by
        by_contra hn; push_neg at hn; exact hk (h.innerPatch.2 _ hn)
      obtain ⟨a,ha,hka⟩ := hex
      exact ⟨.inr ⟨a,ha⟩,k,by rwa [h.innerPatch.1 a ha _ hka] at hk⟩
  let C := h.overlapGraph.connectedComponentMk d
  have hqd := h.changesColumn_face z d hd
  refine ⟨C,⟨Set.mem_iUnion₂.mpr ⟨d,by simp [C],hqd⟩,?_⟩,?_⟩
  · intro e he
    apply (C.mem_supp_iff e).mpr
    by_cases hed : e = d
    · simp [hed,C]
    exact SimpleGraph.ConnectedComponent.sound
      ((show h.overlapGraph.Adj e d from ⟨hed,_,h.changesColumn_face z e he,hqd⟩).reachable)
  · intro D hD
    exact ((D.mem_supp_iff d).mp (hD.2 d hd)).symm

end SosFinitePlanarHistory
end
end TiltedIsing.Impl.Sos
end

/-!
## Current packet

### `columnComponent`

Lean statement, verbatim (in its displayed namespace and section context):

```lean
theorem columnComponent (h : SosFinitePlanarHistory φ) (z : Square)
    (hc : sosPhysicalDisplacement₁ φ.spin h.intermediate.1 z ≠ 0 ∨
      sosPhysicalDisplacement₂ h.intermediate.1 h.finalState.1 z ≠ 0) :
    ∃! C : h.overlapGraph.ConnectedComponent,
      columnReferenceFace φ.spin z ∈ h.componentFootprint C ∧
      ∀ d : h.Defect, h.changesColumn z d → d ∈ C.supp
```

Source-clause mapping:

* Source carrier: a finite planar two-step history on the source footprint reference.
* Column: `z`; the nonzero displacement assumption refers to either stage.
* Conclusion: a unique base component contains the column reference face, and that component contains every defect which changes the column.
* This is a geometric helper for the parent carrier lemma, not a separate replacement of its confinement clause.
-/
