-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-! # Prefix induction on shrinking balls -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Properties that hold eventually in the period on a ball about a point propagate through a
finite prefix. Each step may shrink the ball but may not change its center. The inductive step
sees every previous level on the current ball. -/
theorem ratioBall_prefix_induction {E : Type*} [PseudoMetricSpace E] {x : E} {δ : ℝ}
    (Good : ℕ → ℝ → E → Prop)
    (base : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ᶠ L : ℝ in atTop, ∀ z ∈ ball x ε, Good 0 L z)
    (j : ℕ)
    (step : ∀ k < j, ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (∀ k' ≤ k, ∀ᶠ L : ℝ in atTop, ∀ z ∈ ball x ε, Good k' L z) →
      ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ∀ᶠ L : ℝ in atTop, ∀ z ∈ ball x ε', Good (k+1) L z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ k ≤ j, ∀ᶠ L : ℝ in atTop, ∀ z ∈ ball x ε, Good k L z := by
  induction j with
  | zero =>
    obtain ⟨ε, hε, hεδ, h⟩ := base
    refine ⟨ε, hε, hεδ, fun k hk => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact h
  | succ j ih =>
    obtain ⟨ε, hε, hεδ, h⟩ := ih fun k hk => step k (Nat.lt_succ_of_lt hk)
    obtain ⟨ε', hε', hεε, h'⟩ := step j (Nat.lt_succ_self j) ε hε hεδ h
    refine ⟨ε', hε', hεε.trans hεδ, fun k hk => ?_⟩
    rcases Nat.lt_or_ge k (j+1) with hk' | hk'
    · filter_upwards [h k (Nat.lt_succ_iff.mp hk')] with L hL z hz
      exact hL z (ball_subset_ball hεε hz)
    · obtain rfl : k = j + 1 := le_antisymm hk hk'
      exact h'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
