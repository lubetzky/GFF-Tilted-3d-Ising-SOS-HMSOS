-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowHistoryCoordinates
import Mathlib.Tactic

/-! # Equivalence of the backward-tail and forward-flow equations (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]) -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

variable {Eν Ev : Type*} [NormedAddCommGroup Eν] [NormedAddCommGroup Ev]
  [NormedSpace ℝ Eν] [NormedSpace ℝ Ev] [CompleteSpace Eν] [CompleteSpace Ev]

/-- The recursion in coordinates multiplied by the history weight.
At consecutive scales the weights differ by a factor of 2ʳ. -/
@[expose] def CriticalWeightedStep (x f : CriticalTailCoordinates Eν Ev) : Prop :=
  ∀ j : ℕ,
    criticalTailRatio • x.1 (j + 1) = (2 : ℝ) • x.1 j + f.1 j ∧
      criticalTailRatio • x.2.1 (j + 1) = x.2.1 j + f.2.1 j ∧
      x.2.2 j = f.2.2 j

/-- Bounded solutions of the rescaled forward recursions are exactly
the images of the backward-tail operator. -/
theorem criticalBackwardOperator_eq_iff_weightedStep
    (x f : CriticalTailCoordinates Eν Ev) :
    criticalBackwardOperator f = x ↔ CriticalWeightedStep x f := by
  constructor
  · rintro rfl j
    have hν := criticalGeometricTail_step criticalTailHalf_nonneg criticalTailHalf_lt_one f.1 j
    have hv := criticalGeometricTail_step criticalTailRatio_pos.le criticalTailRatio_lt_one f.2.1 j
    change criticalTailRatio • ((-1 / 2 : ℝ) •
          criticalGeometricTail criticalTailHalf_nonneg criticalTailHalf_lt_one f.1 (j + 1)) =
        (2 : ℝ) • ((-1 / 2 : ℝ) •
          criticalGeometricTail criticalTailHalf_nonneg criticalTailHalf_lt_one f.1 j) + f.1 j ∧
      criticalTailRatio • (-criticalGeometricTail
          criticalTailRatio_pos.le criticalTailRatio_lt_one f.2.1 (j + 1)) =
        -criticalGeometricTail criticalTailRatio_pos.le criticalTailRatio_lt_one f.2.1 j +
          f.2.1 j ∧ f.2.2 j = f.2.2 j
    refine ⟨?_, ?_, rfl⟩
    · rw [hν]
      module
    · rw [hv]
      module
  · intro hx
    have hν : x.1 = (-1 / 2 : ℝ) •
        criticalGeometricTail criticalTailHalf_nonneg criticalTailHalf_lt_one f.1 := by
      have hstep (j : ℕ) : ((-2 : ℝ) • x.1) j =
          f.1 j + (criticalTailRatio / 2) • ((-2 : ℝ) • x.1) (j + 1) := by
        have h := (hx j).1
        change (-2 : ℝ) • x.1 j = f.1 j + (criticalTailRatio / 2) • ((-2 : ℝ) • x.1 (j + 1))
        rw [smul_smul, show criticalTailRatio / 2 * (-2) = -criticalTailRatio by ring,
          neg_smul criticalTailRatio (x.1 (j + 1)), h]
        module
      have he := criticalGeometricTail_eq_of_step criticalTailHalf_nonneg criticalTailHalf_lt_one
        f.1 ((-2 : ℝ) • x.1) hstep
      rw [← he, smul_smul, show (-1 / 2 : ℝ) * (-2) = 1 by norm_num, one_smul]
    have hv : x.2.1 =
        -criticalGeometricTail criticalTailRatio_pos.le criticalTailRatio_lt_one f.2.1 := by
      have hstep (j : ℕ) : (-x.2.1) j = f.2.1 j + criticalTailRatio • (-x.2.1) (j + 1) := by
        change -x.2.1 j = f.2.1 j + criticalTailRatio • (-x.2.1 (j + 1))
        rw [smul_neg, (hx j).2.1]
        abel
      rw [← criticalGeometricTail_eq_of_step criticalTailRatio_pos.le criticalTailRatio_lt_one
        f.2.1 (-x.2.1) hstep, neg_neg]
    have hm : x.2.2 = f.2.2 := lp.ext (funext fun j => (hx j).2.2)
    exact Prod.ext hν.symm (Prod.ext hv.symm hm.symm)

/-- The unique weighted solution and its bound from the flat-history
forcing. The source instantiation uses the bounds of §5.4.2 [`sec:critical-flow`]. -/
theorem criticalWeightedStep_existsUnique_of_betaBounds
    (F : CriticalTailCoordinates Eν Ev → CriticalTailCoordinates Eν Ev)
    {ρ B L : ℝ} (hρ : 0 ≤ ρ)
    (hsize : ∀ x, ‖x‖ ≤ ρ → ‖F x‖ ≤ B)
    (hlip : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hB : criticalTailConstant * B ≤ ρ / 2) (hL : criticalTailConstant * L ≤ 1 / 2) :
    ∃ x, ‖x‖ ≤ ρ ∧ CriticalWeightedStep x (F x) ∧
      (∀ y, ‖y‖ ≤ ρ → CriticalWeightedStep y (F y) → y = x) ∧
      ‖x‖ ≤ 2 * (criticalTailConstant * ‖F 0‖) := by
  obtain ⟨x, hx, hfixed, huniq, hsharp⟩ :=
    criticalBackwardOperator_fixedPoint_of_betaBounds F hρ hsize hlip hB hL
  refine ⟨x, hx, (criticalBackwardOperator_eq_iff_weightedStep x (F x)).mp hfixed, ?_, hsharp⟩
  exact fun y hy hstep => huniq y hy ((criticalBackwardOperator_eq_iff_weightedStep y (F y)).mpr hstep)

end TiltedIsing.Impl.RG
