-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickIntegratedComparison

import Mathlib.Tactic

/-! # Reindex the actual pinned anchor sum by labelled line displacements -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- Rooted tuples are determined by their non-root coordinates. -/
@[expose] noncomputable def wickSineRestrictRootZeroEquiv {V X : Type*} [Zero X] (root : V) :
    {x : V → X // x root = 0} ≃ ({v : V // v ≠ root} → X) where
  toFun x v := x.val v
  invFun f := ⟨fun v => if hv : v = root then 0 else f ⟨v, hv⟩, by simp⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    by_cases hv : v = root
    · subst v
      simp [x.property]
    · simp [hv]
  right_inv f := by
    funext v
    simp [v.property]

/-- The selected occurrences identify the zero-pinned displacement
coordinates with the original positions of the child anchors. The
offset is the difference of the two actual child-relative sites and
the order of subtraction follows the orientation of the line. -/
@[expose] noncomputable def wickSineLineAnchorsEquiv {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d pivot) :
    {x : Fin (r + 1) → Pt // x root = 0} ≃ {x : Fin (r + 1) → Pt // x root = 0} :=
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e : ForestPair (Fin (r + 1)) => e.1.2) h.1.val
  let ht := (wickSpanningTrees_isTree h.1.property).connected
  let move (v : {v : Fin (r + 1) // v ≠ root}) : Pt ≃ Pt :=
    let b := jetKernelOneStepParentBlackSlot d h root v
    let w := jetKernelOneStepParentWhiteSlot d h root v
    let z := (jetKernelOneStepRelativeOccurrence d pivot y b).2 -
      (jetKernelOneStepRelativeOccurrence d pivot y w).2
    { toFun := fun x => if d.owner b = v.val then x - z else z - x
      invFun := fun t => if d.owner b = v.val then t + z else z - t
      left_inv := by
        intro x
        split_ifs
        · exact sub_add_cancel x z
        · exact sub_sub_cancel z x
      right_inv := by
        intro x
        split_ifs
        · exact add_sub_cancel_right x z
        · exact sub_sub_cancel z x }
  (wickSineRestrictRootZeroEquiv root).trans
    ((Equiv.piCongrRight move).trans (renormalizedGraphAnchorEquiv G ht root))

/-- The reindexing uses the same anchor function as the normalized
position block. -/
theorem wickSineLineAnchorsEquiv_apply {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d pivot)
    (x : {x : Fin (r + 1) → Pt // x root = 0}) :
    wickSineLineAnchorsEquiv d h root pivot y x = wickSineLineAnchors d h root pivot y x.val := rfl

/-- Summing the normalized independent displacements with the root
indicator is exactly the original sum over the pinned child anchors.
The equivalence holds for any nonnegative test, including a sampled
operator that reads the full retained positions. -/
theorem wickSineLineAnchors_tsum_eq {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d pivot)
    (F : {x : Fin (r + 1) → Pt // x root = 0} → ENNReal) :
    (∑' x : Fin (r + 1) → Pt, if x root = 0 then F (wickSineLineAnchors d h root pivot y x) else 0) =
      ∑' w : {x : Fin (r + 1) → Pt // x root = 0}, F w := by
  let U : Set (Fin (r + 1) → Pt) := {x | x root = 0}
  let V x := F (wickSineLineAnchors d h root pivot y x)
  calc
    _ = ∑' x, U.indicator V x := by
      apply tsum_congr
      intro x
      simp only [Set.indicator, U, V, Set.mem_setOf_eq]
    _ = ∑' x : U, V x.val := (tsum_subtype U V).symm
    _ = _ := (wickSineLineAnchorsEquiv d h root pivot y).tsum_eq F

end TiltedIsing.Impl.RG.Packet3
