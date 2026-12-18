-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveValue
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondFoldedSum

/-! # The recursively evaluated second shell on the checkerboard -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The signed checkerboard contractions of a second-shell tree
converge to the recursive (6.58) value with its prepared child actions. -/
theorem secondFoldedTerm_hasSum_recursiveTreeValue (a w z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w, z)] i).2 ≠ 0)
    (hD : ∀ i : Fin 2, dressingDefined i.val (![(bareCoordinate a, 0), (w, z)] i).2)
    (d : ℕ) (τ : ShellTree 1) (q : Probe 2 (2 * (d + 1))) :
    HasSum (fun p => secondFoldedTerm a w z d τ q p)
      (Functional.recursiveTreeValue a 1 ![(bareCoordinate a, 0), (w, z)] d (Sum.inr τ) q) := by
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  have hR := Functional.hasSum_placedTreeTest_recursiveTreeValue a 1 s hZ hD d (Sum.inr τ) q
  have hT := treeValue_iff_hasSum_placedTreeTest.mpr ⟨hD, hR⟩
  rw [← secondFoldedTerm_tsum_eq_of_treeValue hz d τ q _ hT]
  exact (secondFoldedTerm_summable_norm_of_guards a w z hz hZ hD d τ q).of_norm.hasSum

/-- Away from the local quartic carry, the actual second successor
is the sum of the recursively evaluated signed checkerboard trees. -/
theorem secondRecursiveTreeValue_hasSum_of_step {a w z : ℝ} {U : Action 2}
    (hz : ‖(z : ℂ)‖ < 1)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w, z)] i).2 ≠ 0)
    (hU : Functional.Step a 1 ![(bareCoordinate a, 0), (w, z)] U)
    (d : ℕ) (q : Probe 2 (2 * (d + 1))) :
    HasSum (fun τ : ShellTree 1 =>
      Functional.recursiveTreeValue a 1 ![(bareCoordinate a, 0), (w, z)] d (Sum.inr τ) q)
      (U d q - localQuartic 2 w d q) :=
  (secondFoldedTerm_hasSum_of_step hz hZ hU d q).congr_fun fun τ =>
    (secondFoldedTerm_hasSum_recursiveTreeValue a w z hz hZ hU.1 d τ q).tsum_eq.symm

end TiltedIsing.Impl.Reference.GMT17Printed
