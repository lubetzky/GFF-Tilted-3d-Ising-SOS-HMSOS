-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
public import TiltedIsing.Impl.RG.RouteBSourceScale
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedLocals
import Mathlib.Tactic

/-! # Ordinary size of a source-rescaled physical Route B expansion -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun Filter
open scoped Topology

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The physical expansion stores the matched quartic coordinate at every depth. -/
theorem packet8NativeRunYPhysical_history_quartic
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) (j : ℕ) :
    ((packet8NativeRunYPhysical T).history j).1.2.2 = (T.history.lambda j : ℂ) := by
  have h := congrArg JetLocalCoefficients.quartic
    (T.nativeState_localCoefficients_eq_prescription hT j)
  cases j with
  | zero => exact h
  | succ j => exact h

/-- A source rescaling leaves the physical quartic unchanged. Therefore
arbitrarily small admissibility thresholds on this fixed expansion force
the matched infrared quartic to vanish. -/
theorem packet8NativeRunYPhysical_quarticLimit_eq_zero_of_arbitrary_admissibility
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κ b ρ Cend Cz Cs c₁ cΓ : ℝ}
    (h : ∀ ε > 0, ∃ (ell : ℂ) (δ : ℝ), δ ≤ ε ∧ ∀ j,
      ((packet8NativeRunYPhysical T).routeBScale ell).Admissible
        κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) :
    T.quarticLimit = 0 := by
  have hZero (j : ℕ) : ((packet8NativeRunYPhysical T).history j).1 = 0 := by
    by_contra hn
    let a := ‖((packet8NativeRunYPhysical T).history j).1‖
    have ha : 0 < a := norm_pos_iff.mpr hn
    obtain ⟨ell, δ, hδε, hRun⟩ := h (a / 2) (half_pos ha)
    have hδ : a ≤ δ := ((hRun j).2.2.2.2.2.2 j le_rfl).1
    linarith
  have hLambda (j : ℕ) : T.history.lambda j = 0 := by
    have hq := packet8NativeRunYPhysical_history_quartic T hT j
    rw [hZero j] at hq
    exact Complex.ofReal_eq_zero.mp hq.symm
  have hConstant : Tendsto T.history.lambda atTop (𝓝 (0 : ℝ)) := by
    rw [show T.history.lambda = fun _ => (0 : ℝ) from funext hLambda]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique T.quarticLimit_tendsto hConstant

end TiltedIsing.Impl.RG
