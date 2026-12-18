-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementWeights
import Mathlib.Tactic

/-! # From weighted tree symbols to the tested placement sum -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- A bounded fourth placement moment of the signed word symbol gives
an absolutely summable majorant for the test of (6.17), p. 49. -/
theorem ShellTree.summable_symbolMass_of_placement_bound
    (a : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j) (x : Position) (d : ℕ)
    {C : ℝ} (h : ∀ p : τ.Positions j,
      ((τ.words a j s x p).symbolMass d) * (τ.placementWeight j p) ^ 4 ≤ C) :
    Summable (fun p : τ.Positions j => (τ.words a j s x p).symbolMass d) := by
  have hmajor := (τ.summable_placementWeight_inv_pow j).mul_left C
  refine hmajor.of_nonneg_of_le (fun p => ?_) fun p => ?_
  · exact (norm_nonneg _).trans (norm_treeWords_symbol_le (τ.words a j s x p) d
      (fun _ => 0) (fun _ => 0))
  · rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (τ.placementWeight_ge_one j p)) _)).2 (h p)

/-- Both the test interchange of (6.17), p. 49, and the absolute
placement norm follow from the same weighted bound. -/
theorem ShellTree.hasSum_torusPairing_of_placement_bound
    (a : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j) (x : Position) (d : ℕ)
    (q : Probe (j + 1) (2 * (d + 1))) {C : ℝ} (h : ∀ p : τ.Positions j,
      ((τ.words a j s x p).symbolMass d) * (τ.placementWeight j p) ^ 4 ≤ C) :
    HasSum (fun p : τ.Positions j => torusPairing q ((τ.words a j s x p).symbol d q.color))
      (torusPairing q fun k => ∑' p : τ.Positions j, (τ.words a j s x p).symbol d q.color k) := by
  let : Countable (τ.Positions j) := τ.countable_positions j
  exact treeWords_hasSum_torusPairing_of_symbolMass (τ.words a j s x) q
    (τ.summable_symbolMass_of_placement_bound a j s x d h)

/-- The trivial quartic in (6.47), p. 53, has a singleton placement
sum and hence requires no spatial estimate. -/
theorem summable_trivial_placedTreeTest_norm (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1))
    (q : Probe (j + 2) 4) :
    Summable (fun p : GN.Placements (j + 1) 1 (GN.trivial j) =>
      ‖placedTreeTest a (j + 1) s 1 (GN.trivial j) q p‖) := by
  change Summable (fun _ : Unit => ‖localQuartic (j + 2) (s (Fin.last _)).1 1 q‖)
  exact (hasSum_fintype _).summable

end TiltedIsing.Impl.Reference.GMT17Printed
