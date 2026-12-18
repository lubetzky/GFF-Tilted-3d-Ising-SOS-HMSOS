-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineWickProduction

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineAbsoluteRow

/-! # The production complete-fibre sum in the original center coordinates -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

variable {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

private theorem centeredChild_eq_zero_of_separated
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (U : Item5InputComponent.Value) (i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) (leaf : WickSineLeaf d i)
    (hL : U.sineLeaf i (Prod.fst ∘ z) = some leaf)
    (hz : (z ((d.words i).get leaf.moving)).2 ≠ (z ((d.words i).get leaf.fixed)).2) :
    (item5CenteredChild d mask U i z).2 = 0 := by
  rcases hu : U.slope with _ | ⟨⟨w, a⟩, c⟩
  · simp [Item5InputComponent.Value.sineLeaf, hu] at hL
  · cases ho : item5OrientedSlope d i (Prod.fst ∘ z) w a with
    | none => simp [Item5InputComponent.Value.sineLeaf, hu, ho] at hL
    | some L =>
      have he : {L with coefficient := c} = leaf := by
        simpa only [Item5InputComponent.Value.sineLeaf, hu, ho, Option.bind_some,
          Option.map_some, Option.some.injEq] using hL
      subst leaf
      have hne : (z ((d.words i).get L.moving)).2 ≠ (z ((d.words i).get L.fixed)).2 := hz
      simp only [item5CenteredChild, hu, ho, hne, and_false, ite_false]

/-- Recover the signed sum in the literal absolute center coordinates
of the finite cutoff from the spatially reindexed complete-fibre sum.
Each nonzero centered slope has its moving slot at its fixed slot. -/
theorem item5CenteredWickLabelSum_eq_tsum_centers_of_summable
    (h : ChannelIx d)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (U : Fin (r + 1) → Item5InputComponent.Value)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (α : Fin (q + q + n) → JetLeg) (u : Fin n → Pt) :
    let row (z : Fin (q + q + n) → JetLeg × Pt) :=
      if (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = u j then
        item5CenteredRow d h mask g U z
      else 0
    Summable row →
    item5CenteredWickLabelSum h mask U g root pivot α u = ∑' z, row z := by
  intro row hrow
  let L i := (U i).sineLeaf (d := d) i α
  let k := wickSinePivot L pivot
  let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root k
  let pivotSlot := (d.words root).get (k root)
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z pivotSlot).2 = 0}
  let Y := (i : Fin (r + 1)) → {y : {y : Fin (d.words i).length → JetLeg × Pt //
    (y (k i)).2 = 0} // wickSineRelativeCenter (L i) y.val}
  let X := {x : Fin (r + 1) → Pt // x root = 0}
  let put (v : Y × X) : Z := e.symm ((fun i => (v.1 i).val), v.2)
  have hi : Function.Injective put := by
    intro v w hEq
    have he := e.symm.injective hEq
    apply Prod.ext
    · funext i
      exact Subtype.ext (congrFun (congrArg Prod.fst he) i)
    · exact congrArg (fun p : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d k × X => p.2) he
  rw [tsum_absolutePlacement pivotSlot row hrow]
  unfold item5CenteredWickLabelSum
  apply tsum_congr
  intro t
  let translate (v : Z) := fun j => ((v.val j).1, (v.val j).2 + t)
  let f (v : Z) := row (translate v)
  change (∑' v : Y × X, f (put v)) = ∑' v : Z, f v
  refine hi.tsum_eq (f := f) ?_
  intro v hv
  let z := translate v
  have ht : (fun j => (z j).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = u j := by
    by_contra ht
    exact hv (ite_eq_right ht)
  have hcenter (i : Fin (r + 1)) : wickSineRelativeCenter (L i) ((e v).1 i).val := by
    cases hL : L i with
    | none => trivial
    | some leaf =>
      have hk : k i = leaf.fixed := by simp only [k, wickSinePivot, hL, Option.elim_some]
      have hL' : (U i).sineLeaf i (Prod.fst ∘ z) = some leaf := by
        change (U i).sineLeaf i (fun j => (z j).1) = some leaf
        rw [ht.1]
        exact hL
      have heq : (z ((d.words i).get leaf.moving)).2 =
          (z ((d.words i).get leaf.fixed)).2 := by
        by_contra hne
        apply hv
        change (if _ then item5CenteredRow d h mask g U z else 0) = 0
        rw [ite_eq_left ht, item5CenteredRow,
          Finset.prod_eq_zero (Finset.mem_univ i) (centeredChild_eq_zero_of_separated mask
            (U i) i z leaf hL' hne), zero_mul]
      have hvEq : (v.val ((d.words i).get leaf.moving)).2 =
          (v.val ((d.words i).get leaf.fixed)).2 := add_right_cancel heq
      change (v.val ((d.words i).get leaf.moving)).2 -
        (v.val ((d.words i).get (k i))).2 = 0
      rw [hk, hvEq, sub_self]
  exact ⟨(fun i => ⟨(e v).1 i, hcenter i⟩, (e v).2), e.symm_apply_apply v⟩

end TiltedIsing.Impl.RG.Packet3
