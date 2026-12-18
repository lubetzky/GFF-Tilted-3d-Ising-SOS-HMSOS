-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-! # Fixed-depth uniform convergence under a forced recurrence -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- At each fixed depth, the incoming difference becomes smaller than any
positive activity margin before the next shell is estimated. The one-step
coefficient may grow with depth. -/
theorem eventually_uniform_difference_of_forcing_and_weakStep
    {G : Type*} (Δ F : ℕ → ℝ → G → ℝ≥0∞) (C : ℕ → ℝ≥0∞)
    (margin : ℝ≥0∞) (hMargin : 0 < margin) (hC : ∀ j, C j < ⊤)
    (hSeed : ∀ ε > 0, ∀ᶠ L : ℝ in atTop, ∀ g, Δ 0 L g ≤ ε)
    (hForcing : ∀ j ε, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ g, F j L g ≤ ε)
    (hStep : ∀ j, ∀ᶠ L : ℝ in atTop, ∀ g, Δ j L g ≤ margin →
      Δ (j+1) L g ≤ C j * Δ j L g + F j L g) :
    ∀ j ε, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ g, Δ j L g ≤ ε := by
  intro j
  induction j with
  | zero => exact hSeed
  | succ j ih =>
    intro ε hε
    have hHalf : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
    have hCoeff : C j + 1 < ⊤ := ENNReal.add_lt_top.mpr ⟨hC j, ENNReal.one_lt_top⟩
    let e := (ε/2)/(C j+1)
    have he : 0 < e := ENNReal.div_pos_iff.mpr ⟨hHalf.ne', hCoeff.ne⟩
    filter_upwards [ih (min margin e) (lt_min hMargin he), hForcing j _ hHalf, hStep j]
      with L hΔ hF hL g
    have hSmall : C j * Δ j L g ≤ ε / 2 := by
      calc
        _ ≤ (C j+1)*e := mul_le_mul' le_self_add ((hΔ g).trans (min_le_right _ _))
        _ = _ := by rw [mul_comm]; exact ENNReal.div_mul_cancel (by positivity) hCoeff.ne
    exact (hL g ((hΔ g).trans (min_le_left _ _))).trans
      ((add_le_add hSmall (hF g)).trans_eq (ENNReal.add_halves ε))

end TiltedIsing.Impl.Reference.Packet7R1
