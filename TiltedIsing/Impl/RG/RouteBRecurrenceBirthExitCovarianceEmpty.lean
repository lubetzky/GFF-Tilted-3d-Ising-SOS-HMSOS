-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedChildSlices

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumSiblingRequest
import Mathlib.Tactic

/-! # The ordinary child price at a scalar covariance birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The direction charged to an ordinary scalar child depends on the
original choice of component and the labelled legs. Changing the two
chronological prefixes changes its coefficient with the direction fixed. -/
theorem packet9_vacuumParentOrientations_eq
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1)) :
    Item5VacuumRootedLabel.parentOrientations X j d owner z c i =
      Item5VacuumRootedLabel.parentOrientations Y j d owner z c i := by
  unfold Item5VacuumRootedLabel.parentOrientations
  cases hc : c i <;> simp only [hc, Item5CenteredState.component, item5CenteredChild]
  all_goals split <;> rfl

/-- Both covariance marks use the same diagonal child as an untouched
sibling evaluated on the new prefix. -/
theorem packet9_vacuumCovarianceChild_eq_diagonalSibling
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (hik : i ≠ k)
    (v : Fin h.1.val.toList.length ⊕
      (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (u : Pt)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) :
    Item5VacuumRootedLabel.childMass X Y j d u ⟨owner, ⟨h, c, .inr v⟩, z, x⟩ F κ τ i keep =
      Item5VacuumRootedLabel.childMass Y Y j d u ⟨owner, ⟨h, c, .inl k⟩, z, x⟩ F κ τ i keep := by
  rw [Item5VacuumRootedLabel.childMass_covariance_eq_new,
    Item5VacuumRootedLabel.childMass_inheritedSibling_eq_of_current Y Y j d owner h c k i hik z x rfl rfl]
  simp only [ite_self]

/-- In a covariance-marked scalar channel, an unsourced child uses the
ordinary predecessor slices on the new prefix. Its relative envelope
is independent of the tested anchor, all pivots and the mark position. -/
theorem packet9_vacuumCovarianceEmptyChild_labelSlices
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (i : Fin (r + 1)) (hnil : item5AllocationSlots owner i = [])
    (c : Fin (r + 1) → Item5InputComponent) (hc : c i ∈ Item5CenteredState.selection D (j + 1) [])
    (F : Item5Cutoff) (κ τ : ℝ) {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let J := j + 1
    let s := infraredScale D.shell J
    let ζ := 1 + (Y.history J).2
    let k := owner 0
    let I t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
    ζ ≠ 0 →
    Item5OrdinaryRow.mass (Y.inheritedOrdinaryRegularRows Y J F τ keep k i) κ b s s < ⊤ →
    (D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => Y.inheritedTaylorChild Y J F τ keep k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ∃ E B : I i → ENNReal,
      (∑' z, B z) ≤ ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖ₑ *
        (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          emptyChildLabelMass Y Y j F κ τ b R keep k i (c i) (d.degree i) l else 0) ∧
      ∀ (h : ChannelIx d.family) (u : Pt) (z : ∀ t, I t)
          (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
          (v : Fin h.1.val.toList.length ⊕
            (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))),
        let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
        Item5VacuumRootedLabel.childRequestWeight S b s *
          Item5VacuumRootedLabel.childMass X Y J d u ⟨owner, ⟨h, c, .inr v⟩, z, x⟩ F κ τ i keep ≤ E (z i) ∧
        ENNReal.ofReal ((Item5VacuumRootedLabel.parentOrientations X J d owner z c i).elim 1 (fun _ => R)) *
          E (z i) ≤ B (z i) := by
  intro J s ζ k I hζ hreg hTaylor
  have hik : i ≠ k := by
    intro hi
    have hmem := item5AllocationSlots_mem owner i ⟨0, hi.symm⟩
    exact List.not_mem_nil (hnil ▸ hmem)
  obtain ⟨E, B, hp, hsum⟩ := Item5VacuumRootedLabel.inheritedEmptyChild_labelSlices_of_regularMass
    Y Y j rfl rfl d owner k i hnil c hc F κ τ b R hb hR keep hζ hreg hTaylor
  refine ⟨E, B, hsum, ?_⟩
  intro h u z x v S
  rw [packet9_vacuumCovarianceChild_eq_diagonalSibling X Y J d owner h c k i hik,
    packet9_vacuumParentOrientations_eq X Y J d owner z c i]
  exact hp h u z x

end TiltedIsing.Impl.RG.Weak51
end
