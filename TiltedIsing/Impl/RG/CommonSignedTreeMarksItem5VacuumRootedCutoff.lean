-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedInheritedSum

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover

/-! # The recursive child masses in the original weighted scalar row -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

variable {D : KernelChart}

/-- Read the recursive child factor after restoring the original vacuum
center. This reads the original spatial cover, occurrence cutoff and
segment selector at that address. -/
@[expose] noncomputable def childMass {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (u : Pt) (v : Item5VacuumRootedLabel d m) (F : Item5Cutoff) (κ τ : ℝ)
    (i : Fin (r + 1)) (keep : List (Option ℕ) → Prop) : ENNReal :=
  let out := (item5VacuumRootedLabelEquiv d u).symm v
  let l (k : _) : JetLeg := (Fin.cast d.vacuum k).elim0
  let x (k : _) : Pt := (Fin.cast d.vacuum k).elim0
  let e := (item5VacuumPinnedWord out.1).1 :: (item5VacuumPinnedWord out.1).2
  let pos := jetKernelOneStepOccurrences out.2.2.2.1 l x
  let selected : Bool := match out.2.2.2.2.2 with
    | .inl k => decide (i = k)
    | .inr _ => false
  let site := if j ≠ 0 ∧ subword e out.2.1 i = [] ∧ selected = false then some j else none
  let requests := out.2.childRequests (D := D) (j := j) (fun k => X.history k.val)
    (fun k => Y.history k.val) (X.source j) (Y.source j) d.mask l x i
  ENNReal.ofReal (Real.exp (κ * wickSpatialLength (item5ChildSites d.family (infraredScale D.shell j)
    (Prod.snd ∘ pos) (anchor ∘ e.get) out.2.1 i))) *
    (Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) site requests).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)

/-- Separate the actual reindexed weighted row into its signed parent
mass and the product of the actual child cutoff masses. In the tagged
case the original sum over the possible tag child is preserved. -/
theorem weightedVacuumRow_eq_parentMass_mul_childMass {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (u : Pt) (v : Item5VacuumRootedLabel d m) (F : Item5Cutoff) (κ τ : ℝ)
    (tag : Bool) (tags : Set (Option ℕ)) :
    let out := (item5VacuumRootedLabelEquiv d u).symm v
    let keep (k i : Fin (r + 1)) (ts : List (Option ℕ)) := i = k → ∃ p ∈ ts, p ∈ tags
    Item5Observation.weightedVacuumRow X Y j F κ τ tag tags (item5VacuumPinnedWord out.1)
      ⟨⟨r, d⟩, out.2⟩ =
      if ∀ i, v.2.1.2.1 i ∈ Item5CenteredState.selection D j
        ((item5AllocationSlots v.1 i).map (v.2.2.1 i).2) then
        parentMass X Y j d u v (κ + τ) *
          (if tag then ∑ k, ∏ i, childMass X Y j d u v F κ τ i (keep k i)
            else ∏ i, childMass X Y j d u v F κ τ i (fun _ => True))
      else 0 := by
  intro out keep
  have hsel := item5VacuumRootedLabelEquiv_symm_componentsSelected D j d u v
  unfold Item5Observation.weightedVacuumRow
  rw [show Item5Observation.vacuumComponentsSelected D j (item5VacuumPinnedWord out.1)
    ⟨⟨r, d⟩, out.2⟩ = _ from propext hsel]
  by_cases hc : ∀ i, v.2.1.2.1 i ∈ Item5CenteredState.selection D j
      ((item5AllocationSlots v.1 i).map (v.2.2.1 i).2)
  · simp only [ite_eq_left hc]
    let l (k : _) : JetLeg := (Fin.cast d.vacuum k).elim0
    let x (k : _) : Pt := (Fin.cast d.vacuum k).elim0
    let p := jetKernelOneStepOccurrences out.2.2.2.1 l x
    let s := infraredScale D.shell j
    let H : Hist j := fun k => X.history k.val
    let H' : Hist j := fun k => Y.history k.val
    let raw := out.2.wickFactor (D := D) H H' (X.source j) (Y.source j) d.mask
      (X.paired j).value (Y.paired j).value l x
    let h := out.2.2.1
    let w (i : Fin h.1.val.toList.length) := Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ p) i).1 (wickLineSites h.2.val (Prod.snd ∘ p) i).2)
    have hp : ‖raw‖ₑ * (∏ i, ENNReal.ofReal (w i)) = parentMass X Y j d u v (κ + τ) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (f := w) (fun i _ => Real.exp_nonneg _),
        ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      rfl
    dsimp only [Item5CenteredAddress.weightedCutoffProduct]
    refine congrArg₂ (fun a b : ENNReal => a * b) ?_ ?_
    · exact hp
    · cases tag
      · simp only [Bool.false_eq_true, ite_false]
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [childMass, keep]
        refine congrArg₂ (fun a b : ENNReal => a * b) rfl ?_
        apply congrArg (fun a : Item5AddressFamily => a.cutoffMass F _)
        refine congrArg₂ (Item5ChildRequest.addressList
          (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)) ?_ rfl
        apply ite_cond_congr
        refine congrArg (fun picked : Bool => j ≠ 0 ∧
          subword ((item5VacuumPinnedWord out.1).1 :: (item5VacuumPinnedWord out.1).2) out.2.1 i = [] ∧
            picked = false) ?_
        dsimp only [out]
        generalize ((item5VacuumRootedLabelEquiv d u).symm v).2.2.2.2.2 = mark
        cases mark with
        | inl k => exact decide_eq_decide.mpr Iff.rfl
        | inr _ => rfl
      · simp only [ite_true]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [childMass, keep]
        refine congrArg₂ (fun a b : ENNReal => a * b) rfl ?_
        apply congrArg (fun a : Item5AddressFamily => a.cutoffMass F _)
        refine congrArg₂ (Item5ChildRequest.addressList
          (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)) ?_ rfl
        apply ite_cond_congr
        refine congrArg (fun picked : Bool => j ≠ 0 ∧
          subword ((item5VacuumPinnedWord out.1).1 :: (item5VacuumPinnedWord out.1).2) out.2.1 i = [] ∧
            picked = false) ?_
        dsimp only [out]
        generalize ((item5VacuumRootedLabelEquiv d u).symm v).2.2.2.2.2 = mark
        cases mark with
        | inl k => exact decide_eq_decide.mpr Iff.rfl
        | inr _ => rfl
  · simp only [ite_eq_right hc]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
