-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PathReserve

import Mathlib.Tactic

/-! # Child factors of the path union at one branch -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The reserve at child index c is one except at the children on
the two paths. If the two marks descend to the same child, that child
pays its incoming edge once and continues with both marks. -/
noncomputable def item5BranchPathWeight {r : ℕ} (γ : ℝ) (j : ℕ)
    (T : Fin r → OccurrenceTree) (i k : Fin r) (a : Located (T i)) (b : Located (T k))
    (c : Fin r) : ℝ :=
  if h : i = k then
    if c = i then memory γ j (T i).rootScale * (T i).item5PathUnionWeight γ a (h.symm ▸ b)
    else 1
  else
    (if c = i then memory γ j (T i).rootScale * (T i).item5PathWeight γ a else 1) *
      (if c = k then memory γ j (T k).rootScale * (T k).item5PathWeight γ b else 1)

/-- Multiply the child factors of a branching row. The result is
the union of the two paths in the BBF history tree. -/
theorem item5_prod_branchPathWeight {r l d : ℕ} (γ : ℝ) (j : ℕ)
    (T : Fin r → OccurrenceTree) (i k : Fin r) (a : Located (T i)) (b : Located (T k)) :
    (∏ c, item5BranchPathWeight γ j T i k a b c) =
      (OccurrenceTree.vertex j r l d T).item5PathUnionWeight γ (.descend i a) (.descend k b) := by
  have he :
      (OccurrenceTree.vertex j r l d T).item5PathUnionWeight γ (.descend i a) (.descend k b) =
      if h : i = k then
        memory γ j (T i).rootScale * (T i).item5PathUnionWeight γ a (h.symm ▸ b)
      else
        (memory γ j (T i).rootScale * (T i).item5PathWeight γ a) *
          (memory γ j (T k).rootScale * (T k).item5PathWeight γ b) := rfl
  rw [he]
  by_cases h : i = k
  · subst k
    simp only [item5BranchPathWeight, dite_true, Fintype.prod_ite_eq']
  · simp only [item5BranchPathWeight, h, dite_false, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

/-- The branch spends the two quarters and leaves the appropriate
residual weights for subsequent scale summation. -/
theorem item5_prod_branchPathWeight_charge {r l d : ℕ} (j : ℕ)
    (T : Fin r → OccurrenceTree) (i k : Fin r) (a : Located (T i)) (b : Located (T k))
    (hT : (OccurrenceTree.vertex j r l d T).ScalesOrdered) :
    let s := (OccurrenceTree.vertex j r l d T).meetingScale (.descend i a) (.descend k b)
    (∏ c, item5BranchPathWeight (7 / 8) j T i k a b c) =
      (memory (1 / 4) j a.scale * memory (1 / 4) j b.scale) *
        (memory (5 / 8) s a.scale * memory (5 / 8) s b.scale * memory (3 / 8) j s) := by
  rw [item5_prod_branchPathWeight (l := l) (d := d)]
  exact (OccurrenceTree.vertex j r l d T).item5PathUnionWeight_charge hT (.descend i a) (.descend k b)

end TiltedIsing.Impl.RG.Packet3
