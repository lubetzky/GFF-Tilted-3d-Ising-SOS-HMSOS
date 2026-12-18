-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
public import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic

/-!
# A rooted ordering of the actual BBF tree

(W2). Sorting vertices by distance to the selected root
places every actual parent before its child. The original vertex label
breaks ties, so the enumeration is a bijection, including equal distances.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- `G` is the actual connected graph and `root` its
chosen anchor vertex. The conclusion constructs a bijection, puts that
root first, and puts the existing distance-decreasing parent before each
child. No ordering of the original vertex labels is assumed. -/
theorem jetKernelOneStep_tree_order {r : ℕ}
    (G : SimpleGraph (Fin (r + 1))) (hc : G.Connected) (root : Fin (r + 1)) :
    ∃ e : Fin (r + 1) ≃ Fin (r + 1), e 0 = root ∧
      ∀ v : {v : Fin (r + 1) // v ≠ root},
        (e.symm (renormalizedAnchorParent G hc root v)).val < (e.symm v.val).val := by
  let rank := fun v : ULift.{0} (Fin (r + 1)) => toLex (G.dist v.down root, v.down)
  have hinj : Function.Injective rank := by
    intro v w h
    exact ULift.ext (congrArg (fun a => (ofLex a).2) h)
  let order : LinearOrder (ULift.{0} (Fin (r + 1))) := LinearOrder.lift' rank hinj
  letI : LinearOrder (ULift.{0} (Fin (r + 1))) := order
  letI : LE (ULift.{0} (Fin (r + 1))) := order.toLE
  letI : LT (ULift.{0} (Fin (r + 1))) := order.toLT
  letI : Preorder (ULift.{0} (Fin (r + 1))) := order.toPreorder
  letI : PartialOrder (ULift.{0} (Fin (r + 1))) := order.toPartialOrder
  let e := Fintype.orderIsoFinOfCardEq (ULift.{0} (Fin (r + 1)))
    (by simp : Fintype.card (ULift.{0} (Fin (r + 1))) = r + 1)
  have hroot : ∀ v : ULift.{0} (Fin (r + 1)), ULift.up root ≤ v := by
    intro v
    by_cases hv : v.down = root
    · have he : v = ULift.up root := ULift.ext hv
      subst v
      change rank (ULift.up root) ≤ rank (ULift.up root)
      exact le_rfl
    · have hd : 0 < G.dist v.down root := hc.pos_dist_of_ne hv
      change rank (ULift.up root) ≤ rank v
      apply le_of_lt
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by simpa [rank] using hd))
  have hzero : e.symm (ULift.up root) = 0 := by
    apply le_antisymm
    · have h := e.symm.monotone (hroot (e 0))
      simpa only [e.symm_apply_apply] using h
    · exact Fin.zero_le _
  have he0 : e 0 = ULift.up root :=
    (congrArg e hzero).symm.trans (e.apply_symm_apply _)
  refine ⟨e.toEquiv.trans Equiv.ulift, congrArg ULift.down he0, ?_⟩
  intro v
  have hp : (ULift.up (renormalizedAnchorParent G hc root v) : ULift.{0} (Fin (r + 1))) <
      ULift.up v.val := by
    change rank (ULift.up (renormalizedAnchorParent G hc root v)) < rank (ULift.up v.val)
    exact Prod.Lex.toLex_lt_toLex.mpr
      (Or.inl (renormalizedAnchorParent_decreases G hc root v))
  exact e.symm.strictMono hp

end TiltedIsing.Impl.RG
