-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedBilinear

/-! # The marked source slots in the actual color-selected Wick datum -/

public section

namespace TiltedIsing.Impl.RG

/-- In a canonical color datum, decode the role of an occurrence from its
original child slot. Wick reordering changes neither the input word order
nor the retained selection of that child (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem JetKernelOneStepColorDatum.wordSlot_role {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (v : Fin r) (i : Fin (d.family.words v).length) :
    let role := jetKernelOneStepInputRole d.selection
      (fun j l => jetKernelOneStepColorRepresentative (d.color j l))
    let e := firstTreeBalancedRoleEnum role d.balanced
    let l := Fin.cast (d.length v) i
    role (e ((d.family.words v).get i)) =
      if l ∈ (d.selection v).val then .external
      else if d.color v l = true then .fastBlack else .fastWhite := by
  intro role e l
  have hword :
      e ((d.family.words v).get i) =
        jetKernelOneStepInputEnum (fun j => d.degree j + 2) ⟨v, l⟩ := by
    let w := jetKernelOneStepInputWords (fun j => d.degree j + 2) v
    have hi : i.val < (w.map (⇑e.symm)).length := i.isLt
    have hi' : i.val < w.length := by simpa using hi
    have hget : (w.map (⇑e.symm))[i.val]'hi = e.symm (w[i.val]'hi') :=
      List.getElem_map (⇑e.symm) (h := hi)
    change e ((w.map (⇑e.symm))[i.val]'hi) = _
    calc
      _ = e (e.symm (w[i.val]'hi')) := congrArg e hget
      _ = _ := by
        rw [Equiv.apply_symm_apply]
        exact List.getElem_ofFn (f := fun j =>
          jetKernelOneStepInputEnum (fun u => d.degree u + 2) ⟨v, j⟩) hi'
  rw [hword]
  change jetKernelOneStepInputRole d.selection
    (fun j k => jetKernelOneStepColorRepresentative (d.color j k))
    ((jetKernelOneStepInputEnum (fun j => d.degree j + 2)) ⟨v, l⟩) = _
  unfold jetKernelOneStepInputRole
  rw [(jetKernelOneStepInputEnum (fun j => d.degree j + 2)).symm_apply_apply]
  by_cases hmem : l ∈ (d.selection v).val
  · simp [hmem]
  · cases hc : d.color v l <;> simp [hmem, hc, jetKernelOneStepColorRepresentative]

/-- The black marked slot can occur in the contracted black block or
in the retained block. The white marked slot can occur in the contracted
white block or in the retained block. These exclusions follow from the
canonical datum and the actual mask on the marked child (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.markedSlots_exclude_oppositeBlocks {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (v : Fin r)
    (α : Fin (d.family.words v).length → JetLeg) (hα : d.mask v α)
    (i j : Fin (d.family.words v).length)
    (hi : (α i).1.val % 2 = 0) (hj : (α j).1.val % 2 ≠ 0) :
    (∀ l, sourceWhiteBlock d.pairs d.external l ≠ (d.family.words v).get i) ∧
    (∀ l, sourceBlackBlock d.pairs d.external l ≠ (d.family.words v).get j) := by
  let role := jetKernelOneStepInputRole d.selection
      (fun u l => jetKernelOneStepColorRepresentative (d.color u l))
  let e := firstTreeBalancedRoleEnum role d.balanced
  have hci := (hα i).mp hi
  have hcj : ¬ d.color v (Fin.cast (d.length v) j) = true := fun h => hj ((hα j).mpr h)
  have hri : role (e ((d.family.words v).get i)) ≠ .fastWhite := by
    rw [show role (e ((d.family.words v).get i)) = _ from d.wordSlot_role v i, ite_eq_left hci]
    split <;> decide
  have hrj : role (e ((d.family.words v).get j)) ≠ .fastBlack := by
    rw [show role (e ((d.family.words v).get j)) = _ from d.wordSlot_role v j, ite_eq_right hcj]
    split <;> decide
  refine ⟨fun l hl => hri ?_, fun l hl => hrj ?_⟩
  · rw [← hl]
    exact firstTreeBalancedRoleEnum_white role d.balanced l
  · rw [← hl]
    exact firstTreeBalancedRoleEnum_black role d.balanced l

end TiltedIsing.Impl.RG
