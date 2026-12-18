-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumChildren
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEmptyColorSlices

/-! # Ordinary children of the one-sided source scalar -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- An empty allocated child of a nonempty scalar word is an unchanged
ordinary sibling on the same cutoff. The allocation proves that it is
different from the owner of source slot zero. -/
theorem unmarkedVacuumEmptyChild_eq_diagonalSibling {D : KernelChart} {r m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = []) (u : Pt)
    (z : (t : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (F : Item5Cutoff) :
    let H : Hist j := fun t => X.history t.val
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl (owner 0)⟩, z, x⟩
    ‖(Item5CenteredState.localState D).childPart H (X.source j)
        S.word (c i) d.family d.mask i p.1 (.inr ())‖ₑ +
      (if c i = .regular ∧ d.mask i S.legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
          (X.addressRemainder j S).cutoffMass F (fun _ _ _ => 1) else 0) =
      Item5VacuumRootedLabel.childMass X X j d u v F 0 0 i (fun _ => True) := by
  intro H S p v
  have hik : i ≠ owner 0 := by
    intro he
    have hm := item5AllocationSlots_mem owner i (⟨0, he.symm⟩ : {t : Fin (m + 1) // owner t = i})
    rw [hi] at hm
    exact List.not_mem_nil hm
  rw [Item5VacuumRootedLabel.childMass_inheritedSibling_eq_of_current X X j d
    owner h c (owner 0) i hik z x rfl rfl u F 0 0 (fun _ => True)]
  have hw : Item5AddressFamily.allSegmentsWeight D 0 (fun _ => True) = (fun _ _ _ => 1) := by
    funext ts links edges
    simp [Item5AddressFamily.allSegmentsWeight]
  simp only [hw, ite_true, ite_self, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  split_ifs <;> rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
