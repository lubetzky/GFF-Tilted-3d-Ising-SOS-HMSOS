-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff
import Mathlib.Tactic

/-! # Restore child births from rooted placements to the original cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

private theorem sum_fibre_le_of_subtypeEquiv {G C I : Type}
    {p : C → Prop} (E : G ≃ {v : C // p v}) (project : C → I)
    (row : C → ENNReal) (a : I) (ha : ∀ v, project v = a → p v) :
    (∑' v : {v : C // project v = a}, row v.val) ≤
      ∑' v : {v : G // project (E v).val = a}, row (E v.val).val := by
  let lift (v : {v : C // project v = a}) :
      {v : G // project (E v).val = a} :=
    ⟨E.symm ⟨v.val, ha v.val v.property⟩, by rw [E.apply_symm_apply]; exact v.property⟩
  have he (v : {v : C // project v = a}) : (E (lift v).val).val = v.val :=
    congrArg Subtype.val (E.apply_symm_apply _)
  have hinj : Function.Injective lift := by
    intro v v' h
    apply Subtype.ext
    exact (he v).symm.trans ((congrArg (fun x => (E x.val).val) h).trans (he v'))
  calc
    _ = ∑' v, row (E (lift v).val).val := tsum_congr fun v => congrArg row (he v).symm
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun v => row (E v.val).val)

/-- Group the actual child-marked columns by arity, allocation, component
tuple and selected child. This comparison uses the same path and tag
weight in both coordinates and applies at the birth shell itself. -/
theorem sourceWickBranch_child_env_of_grouped {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (κ τ b : ℝ) (keep : List (Option ℕ) → Prop)
    (cap : ∀ r, (Fin (m + 1) → Fin (r + 2)) → (Fin (r + 2) → Item5InputComponent) →
      Fin (r + 2) → ENNReal) :
    let A := X.sourceWickAddresses Y j false
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (∀ r owner c k, Env (InheritedFixedAllocationColumn.row (X := X) (Y := Y) (j := j)
      (pivot := pivot r) (owner := owner) (c := c) (k := k) F κ τ b keep) (cap r owner c k)) →
    Env (fun u (a : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) =>
      if X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child then
        item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j false m)
          F w κ b s t u a else 0)
      (∑' r, ∑' owner, ∑' c, ∑' k, cap r owner c k) := by
  intro A s t w henv
  let G := InheritedGroupedColumn X Y j m pivot
  let E := inheritedGroupedEquiv X Y j m pivot
  let R := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
  let project (v : G) := (R (E v).val).original
  let row (u : Pt) (v : G) := Item5PlacedCutoffColumn.row F w κ b s t u (R (E v).val)
  have hG : Env row (∑' r, ∑' owner, ∑' c, ∑' k, cap r owner c k) := by
    choose B hB hsum using henv
    let C (v : G) := B v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
    refine ⟨C, ?_, ?_⟩
    · rintro u ⟨r, owner, c, k, d, π, h, z, x, a⟩
      exact hB r owner c k u ⟨d, π, h, z, x, a⟩
    · simp only [G, InheritedGroupedColumn, ENNReal.tsum_sigma', C]
      refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun owner =>
        ENNReal.tsum_le_tsum fun c => ENNReal.tsum_le_tsum fun k => ?_
      simpa only [ENNReal.tsum_sigma'] using hsum r owner c k
  refine hG.fiber project fun u a => ?_
  by_cases ha : X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child
  · rw [ite_eq_left ha]
    refine (Item5RootedCutoffColumn.original_row_le_rooted_fibre X Y j m pivot F w κ b s t u a).trans ?_
    let read (v : Item5RootedCutoffColumn X Y j m pivot) := (R v).original
    let value (v : Item5RootedCutoffColumn X Y j m pivot) :=
      Item5PlacedCutoffColumn.row F w κ b s t u (R v)
    have hchild (v : Item5RootedCutoffColumn X Y j m pivot) (hv : read v = a) :
        isChildColumn v := by
      apply (placed_rooted_child_iff v).mp
      change X.sourceWickMarkKind Y j false ((read v).1.atAnchor 0) (read v).2 = .child
      rw [hv]
      exact ha
    have hsum := sum_fibre_le_of_subtypeEquiv E read value a hchild
    with_reducible exact hsum
  · exact (ite_eq_right ha).trans_le zero_le

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
