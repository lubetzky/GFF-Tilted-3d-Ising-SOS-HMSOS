-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchTreeAssembly
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryTreeFiber
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementSummation
import Mathlib.Tactic

/-! # Signed second-shell regrouping at every printed tree -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The complete resolved child fibres agree with the actual fast test
of each printed tree. At branching trees the sum is over all relative
child translations before the retained permutations are collected. -/
theorem secondTreeFast_eq_printed_tree_fibers :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ)
        (τ : {τ : ShellTree 1 // secondParentOrder τ = n}),
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        (∑' p : τ.val.Positions 1, ∑' t :
          {t : SecondCompleteRelativeIndex n d // secondCompletePrintedPlacement t = some ⟨τ, p⟩},
          torusPairing q (secondCompletePrintedSymbol a w z t.val q.color)) =
        torusPairing q (fun k => ∑' p : τ.val.Positions 1,
          (secondTreeFastWords a s τ.val 0 p).symbol d q.color k) := by
  obtain ⟨r, hr, H⟩ := secondCompleteRelativeTest_summable_norm_order
  refine ⟨r, hr, fun a w ha hw z hz d hd q n τ => ?_⟩
  obtain ⟨τ, hτ⟩ := τ
  cases τ with
  | inl τ =>
    change 0 = n at hτ
    subst n
    obtain ⟨s, endpoints⟩ := τ
    intro hist
    have hz₀ : |z| ≤ 1 / 2 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hz
    have hZ : 0 < 1 + z := by linarith only [(abs_le.mp hz₀).1]
    have hHistZ : ∀ i : Fin 2, 1 + (hist i).2 ≠ 0 := by
      intro i
      fin_cases i
      · norm_num [hist]
      · exact hZ.ne'
    have hHistD : ∀ i : Fin 2, dressingDefined i.val (hist i).2 := by
      intro i
      fin_cases i
      · intro k _
        change 1 + 0 * cutoffLift 0 k ≠ 0
        simp
      · intro k _
        exact (dressedDenominator_pos_of_positive_divisor hZ k).ne'
    let τ : ShellTree 1 := .inl ⟨s, endpoints⟩
    let hCount : Countable (τ.Positions 1) := τ.countable_positions 1
    have hs := treeWords_hasSum_torusPairing_of_symbolMass (secondTreeFastWords a hist τ 0) q
      (secondTree_summable_symbolMass_parts a hist hHistZ hHistD τ d).2
    rw [← hs.tsum_eq]
    apply tsum_congr
    intro p
    exact secondPrinted_unary_placement_fiber_eq a w z (hz.trans_lt (by norm_num)) endpoints p q
  | inr branch =>
    obtain ⟨m, c⟩ := branch
    change m + 1 = n at hτ
    subst n
    have hF := ((H a w ha hw z hz d hd q (m + 1)).of_norm).congr
      (fun A => (secondCompletePrintedTest_eq_relative a w z A q).symm)
    exact secondPrinted_branch_tree_fibers_eq a w z hz c q hF

/-- Regroup the signed printed second successor at each parent insertion
count, using the complete resolved relative series. -/
theorem secondTreeFast_hasSum_resolved_order :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ),
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        HasSum (fun τ : {τ : ShellTree 1 // secondParentOrder τ = n} =>
          torusPairing q (fun k => ∑' p : τ.val.Positions 1,
            (secondTreeFastWords a s τ.val 0 p).symbol d q.color k))
          (∑' t : SecondCompleteRelativeIndex n d,
            torusPairing q (secondCompleteRelativeSymbol a w z t q.color)) :=
  secondTreeFast_hasSum_resolved_order_of_tree_fibers secondTreeFast_eq_printed_tree_fibers

end TiltedIsing.Impl.Reference.GMT17Printed
