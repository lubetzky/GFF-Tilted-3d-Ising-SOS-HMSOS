-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.C3OrdinaryHistoryMark
import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12
import TiltedIsing.Impl.Reference.SelectedOrdinaryInputBound

/-! # Native history disc for the sampled density prefix -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The C.3 history's kinetic ratios and quartics are both linear in the
coupling on one disc across the selected member. The outer cap is chosen
before selecting that member. -/
theorem packet8Density_selectedLinearHistory_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ i (g : ℂ), ‖g‖ < r → ∀ j,
        let D := packet7C3SelectedChart P i
        ‖nativeStepRatio D g j‖ ≤ M * ‖g‖ ∧
          ‖packet7C3ComplexQuartic D j g‖ ≤ M * ‖g‖ := by
  obtain ⟨_, _, SR, hSR, _, hR0⟩ :=
    packet7C3SelectedR0WithIncrementRate_of_proposition10 support hsupport hPrinted
  obtain ⟨SN, hSN, hScalar⟩ :=
    Weak51.packet8C3NativeScalarForcing_of_quarticIncrementRate support hsupport
  refine ⟨min SR SN, lt_min hSR hSN, ?_⟩
  intro W b s P hs
  obtain ⟨R, hR, hInc, _, _⟩ := hR0 W s b P (hs.trans (min_le_left ..))
  have hRate := packet7R0QuarticIncrementRate_of_ball hR hInc
  obtain ⟨rz, Mz, hrz, hMz, hz⟩ := hScalar P (hs.trans (min_le_right ..)) hRate
  obtain ⟨rq, hrq, Mq, _, hq⟩ := selectedOrdinaryRunningQuartic_budget_of_incrementRate P hRate
  refine ⟨min rz rq, max Mz Mq, lt_min hrz hrq, hMz.trans_le (le_max_left ..), ?_⟩
  intro i g hg j
  exact ⟨((hz i g (hg.trans_le (min_le_left ..))).1 j).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)),
    ((hq i g (hg.trans_le (min_le_right ..))).2.2 j).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩

end TiltedIsing.Impl.Reference.Packet7R1
