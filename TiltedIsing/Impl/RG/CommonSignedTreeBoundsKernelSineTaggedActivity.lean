-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAddressActivity

import Mathlib.Tactic

/-! # Initial tags in the positive sine input activity -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- Refinement into finite sine components preserves exactly the
initial-tagged joined mass. Only propagated remainder addresses carry
an initial tag. The old-local and kinetic-subtraction slopes can
contribute to the total incoming budget at their own addresses. -/
theorem KernelChart.sineInputActivity_initial_sum_eq_of_joined
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (κ b s radius : ℝ) (hb : 0 < b) (hs : 0 < s)
    (hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) :
    let Q := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
      ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize (1 + KernelChart.z H)⁻¹)
    let I := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
    let F (i : I) := ∑ u : sineAddressComponents i, D.sineInputActivity H R i u κ b s radius
    D.oldUnitRootInput H (R.insert (D.oldLocal H)) = Q ∧
      (∑' i : {i : I // Q.initialR i = true}, F i.val) =
        ∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s := by
  intro Q I F
  constructor
  · unfold KernelChart.oldUnitRootInput
    rw [ite_eq_right (Nat.succ_ne_zero j)]
  · let e : {i : R.Ix // R.initialR i = true} ≃ {i : I // Q.initialR i = true} :=
      { toFun i := ⟨Sum.inr (Sum.inr (Sum.inr i.val)), i.property⟩
        invFun i := match i with
          | ⟨.inl _, he⟩ => nomatch he
          | ⟨.inr (.inl _), he⟩ => nomatch he
          | ⟨.inr (.inr (.inl _)), he⟩ => nomatch he
          | ⟨.inr (.inr (.inr k)), he⟩ => ⟨k, he⟩
        left_inv _ := rfl
        right_inv i := by
          rcases i with ⟨i | i | i | i, hi⟩
          · exact Bool.noConfusion hi
          · exact Bool.noConfusion hi
          · exact Bool.noConfusion hi
          · rfl }
    calc
      _ = ∑' i : {i : R.Ix // R.initialR i = true}, F (e i).val :=
        (e.tsum_eq (fun i => F i.val)).symm
      _ = _ := by
        apply tsum_congr
        intro i
        change (∑ u : Unit, D.sineInputActivity H R (.inr (.inr (.inr i.val))) u κ b s radius) = _
        rw [Fintype.sum_unique, D.sineInputActivity_eq_joined_of_none
          H R (.inr (.inr (.inr i.val))) () κ b s radius hb hs hR rfl]
        rfl

end TiltedIsing.Impl.RG.Packet3
