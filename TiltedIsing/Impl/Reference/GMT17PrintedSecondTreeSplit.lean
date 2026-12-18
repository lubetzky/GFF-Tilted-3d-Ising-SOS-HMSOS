-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryJets
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondRecursiveFolded
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementSummation
import TiltedIsing.Impl.Reference.GMT17PrintedTreeIntegrability

/-! # Fast and all-slow parts of the recursively evaluated second trees -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The fast part of a second-shell tree. A connected branching vertex
already has a nonempty fast complement. The inherited unary vertex
also has an all-slow contribution, treated separately. -/
noncomputable def secondTreeFastWords (a : ℝ) (s : ShellHistory 1) :
    (τ : ShellTree 1) → Position → τ.Positions 1 → TreeWords
  | .inl child, x, p =>
    contractFastChildren 1 (s (Fin.last 1)).2 (s := 0) (fun _ => secondUnarySlowWords a s child x p)
  | .inr branch, x, p => ShellTree.words a 1 s (.inr branch) x p

/-- The inherited all-slow part of a second-shell tree. The isolated
local endpoint lies in the other branch of `GN`. -/
noncomputable def secondTreeSlowWords (a : ℝ) (s : ShellHistory 1) :
    (τ : ShellTree 1) → Position → τ.Positions 1 → TreeWords
  | .inl child, x, p => secondUnarySlowWords a s child x p
  | .inr _, _, _ => []

/-- Split a placed nontrivial second-shell tree in its original
coordinates, retaining every fast selection and the unary all-slow part. -/
theorem secondTree_words_eq_slow_append_fast (a : ℝ) (s : ShellHistory 1) (τ : ShellTree 1)
    (x : Position) (p : τ.Positions 1) :
    τ.words a 1 s x p = secondTreeSlowWords a s τ x p ++ secondTreeFastWords a s τ x p := by
  rcases τ with τ | τ
  · rw [ShellTree.words, contractChildren, if_pos rfl]
    rfl
  · rfl

private theorem TreeWords.symbol_append_eq (P Q : TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (P ++ Q : TreeWords).symbol d c k = P.symbol d c k + Q.symbol d c k := by
  rw [TreeWords.symbol, List.map_append, List.sum_append]
  rfl

private theorem TreeWords.symbolMass_append_eq (P Q : TreeWords) (d : ℕ) :
    (P ++ Q : TreeWords).symbolMass d = P.symbolMass d + Q.symbolMass d := by
  rw [TreeWords.symbolMass, List.map_append, List.sum_append]
  rfl

private theorem TreeWords.symbolMass_nonneg (P : TreeWords) (d : ℕ) :
    0 ≤ P.symbolMass d :=
  (norm_nonneg _).trans (norm_treeWords_symbol_le P d (fun _ => 0) (fun _ => 0))

/-- D4 separately dominates the fast and the all-slow placement
symbols. In particular the split can be made before testing each part. -/
theorem secondTree_summable_symbolMass_parts (a : ℝ) (s : ShellHistory 1)
    (hZ : ∀ i : Fin 2, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin 2, dressingDefined i.val (s i).2) (τ : ShellTree 1) (d : ℕ) :
    Summable (fun p : τ.Positions 1 => (secondTreeSlowWords a s τ 0 p).symbolMass d) ∧
    Summable (fun p : τ.Positions 1 => (secondTreeFastWords a s τ 0 p).symbolMass d) := by
  obtain ⟨C, _, h⟩ := τ.symbolMass_placement_bound a 1 s hZ hD d
  have hs := τ.summable_symbolMass_of_placement_bound a 1 s 0 d (h 0)
  have hsum (p : τ.Positions 1) :
      (τ.words a 1 s 0 p).symbolMass d =
        (secondTreeSlowWords a s τ 0 p).symbolMass d +
        (secondTreeFastWords a s τ 0 p).symbolMass d := by
    rw [secondTree_words_eq_slow_append_fast, TreeWords.symbolMass_append_eq]
  constructor
  · refine hs.of_nonneg_of_le (fun p => TreeWords.symbolMass_nonneg _ _) (fun p => ?_)
    rw [hsum]
    exact le_add_of_nonneg_right (TreeWords.symbolMass_nonneg _ _)
  · refine hs.of_nonneg_of_le (fun p => TreeWords.symbolMass_nonneg _ _) (fun p => ?_)
    rw [hsum]
    exact le_add_of_nonneg_left (TreeWords.symbolMass_nonneg _ _)

/-- The fast and all-slow conserving values of a placed second-shell tree
add to its actual recursive (6.58) value. In each part the test follows
the placement sum. -/
theorem secondRecursiveTreeValue_eq_slow_add_fast
    (a : ℝ) (s : ShellHistory 1) (hZ : ∀ i : Fin 2, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin 2, dressingDefined i.val (s i).2) (τ : ShellTree 1) (d : ℕ)
    (q : Probe 2 (2 * (d + 1))) :
    Functional.recursiveTreeValue a 1 s d (Sum.inr τ) q =
      torusPairing q (fun k => ∑' p : τ.Positions 1, (secondTreeSlowWords a s τ 0 p).symbol d q.color k) +
      torusPairing q (fun k => ∑' p : τ.Positions 1, (secondTreeFastWords a s τ 0 p).symbol d q.color k) := by
  let count : Countable (τ.Positions 1) := τ.countable_positions 1
  obtain ⟨hS, hF⟩ := secondTree_summable_symbolMass_parts a s hZ hD τ d
  have hs := treeWords_hasSum_torusPairing_of_symbolMass (secondTreeSlowWords a s τ 0) q hS
  have hf := treeWords_hasSum_torusPairing_of_symbolMass (secondTreeFastWords a s τ 0) q hF
  have hadd := hs.add hf
  have he (p : τ.Positions 1) :
      placedTreeTest a 1 s d (Sum.inr τ) q p =
        torusPairing q ((secondTreeSlowWords a s τ 0 p).symbol d q.color) +
        torusPairing q ((secondTreeFastWords a s τ 0 p).symbol d q.color) := by
    change torusPairing q ((τ.words a 1 s 0 p).symbol d q.color) = _
    rw [secondTree_words_eq_slow_append_fast]
    let A := (secondTreeSlowWords a s τ 0 p).symbol d q.color
    let B := (secondTreeFastWords a s τ 0 p).symbol d q.color
    rw [show (secondTreeSlowWords a s τ 0 p ++ secondTreeFastWords a s τ 0 p : TreeWords).symbol d q.color =
      fun k => A k + B k from funext (TreeWords.symbol_append_eq _ _ _ _)]
    unfold torusPairing
    simp only [add_mul]
    rw [MeasureTheory.integral_add, mul_add]
    · exact integrable_torusTest_of_continuous q ((secondTreeSlowWords a s τ 0 p).continuous_symbol d q.color)
    · exact integrable_torusTest_of_continuous q ((secondTreeFastWords a s τ 0 p).continuous_symbol d q.color)
  have hd := Functional.hasSum_placedTreeTest_recursiveTreeValue a 1 s hZ hD d (Sum.inr τ) q
  exact hd.unique (hadd.congr_fun he)

/-- Once the full fast series is summed, the outer printed sum
determines the series of all-slow continuations by subtraction.
The isolated local quartic of (6.47), p. 53, occurs exactly once. -/
theorem Functional.Step.second_slow_hasSum_of_fast_hasSum {a w z : ℝ} {U : Action 2}
    (hz : ‖(z : ℂ)‖ < 1)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w, z)] i).2 ≠ 0)
    (hU : Functional.Step a 1 ![(bareCoordinate a, 0), (w, z)] U)
    (d : ℕ) (q : Probe 2 (2 * (d + 1))) (fast : ℂ) :
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    HasSum (fun τ : ShellTree 1 => torusPairing q (fun k => ∑' p : τ.Positions 1,
      (secondTreeFastWords a s τ 0 p).symbol d q.color k)) fast →
    HasSum (fun τ : ShellTree 1 => torusPairing q (fun k => ∑' p : τ.Positions 1,
      (secondTreeSlowWords a s τ 0 p).symbol d q.color k))
      (U d q - localQuartic 2 w d q - fast) := by
  intro s hFast
  have hPrinted := secondRecursiveTreeValue_hasSum_of_step hz hZ hU d q
  refine (hPrinted.sub hFast).congr_fun fun τ => ?_
  change _ = Functional.recursiveTreeValue a 1 s d (Sum.inr τ) q -
    torusPairing q (fun k => ∑' p : τ.Positions 1, (secondTreeFastWords a s τ 0 p).symbol d q.color k)
  rw [secondRecursiveTreeValue_eq_slow_add_fast a s hZ hU.1, add_sub_cancel_right]

end TiltedIsing.Impl.Reference.GMT17Printed
