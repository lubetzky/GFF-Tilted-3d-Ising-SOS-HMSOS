-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedHistoryOn
import TiltedIsing.Impl.RG.RouteBPhysicalHistoryPricesOn
import TiltedIsing.Impl.RG.BulkFirstStepRates

/-! # A common ratio disc for the projected Route B comparison -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The signed history comparison puts both incoming ratios in a prescribed
disc after a common cold cutoff. The physical ratio spends half of the
allowance and the signed history difference spends the other half. -/
theorem packet8RouteBProjected_ratioDiscOn_of_innerR0
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hMark : Packet8C3OrdinaryHistoryMarkOn P)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    (hCap : P.hRun.selection.s.val ≤ (packet7C3SelectedR0WithIncrementRate_of_proposition10
      P.hRun.support.val P.hRun.support.property hPrinted).choose_spec.2.choose)
    {a : ℝ} (ha : 0 < a) :
    Packet8AtomicEventuallyOn P fun A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      ∀ (b : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) hfin (ell : ℝ),
        let X := (routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
          (routeBOrientedTaylorRun (movingNativeChart T.outer) b g c V hfin)).routeBScale ell
        let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
        ∀ j, ‖(X.history j).2‖ ≤ a / 4 ∧ ‖(Y.history j).2‖ ≤ a / 4 := by
  obtain ⟨H, hH, hHistory⟩ :=
    packet8RouteBProjected_historyDifferenceOn_of_innerR0 P hPrinted hQuartic hMark hCaps hCap
  have hPhysical := packet8RouteBPhysical_historyPricesOn_of_causalCaps P hCaps
    (δ := 1) one_pos (Cz := a / 8) (by positivity)
  obtain ⟨B, q, hq, hDecay⟩ := P.nativeScale_decay
  have hSmall := (firstBulkRate_tendsto_zero B q hq).eventually_le_const
    (show 0 < a / (8 * H) by positivity)
  obtain ⟨βcold, hCold⟩ := eventually_atTop.mp (hDecay.and hSmall)
  have hMemory (j : ℕ) : decay (1/32 : ℝ)^j ≤ 1 := by
    apply pow_le_one₀ (decay_pos _).le
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  filter_upwards [hHistory, hPhysical, eventually_ge_atTop βcold] with β₀ hHist hPhys hβcold
  intro hbase β hβ hb x y hx T g b c V hfin ell X Y j
  obtain ⟨hScale, hLimit⟩ := hCold β (hβcold.trans ((le_max_right ..).trans hβ))
  let d := P.nativeScale β ⟨(x,y), hx⟩
  have hd : d ≤ a / (8 * H) := (hScale ⟨(x,y), hx⟩).trans hLimit
  have hPrice : H * d ≤ a / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * H)).mp hd
    linarith only [show d * (8 * H) = 8 * (H * d) by ring, h]
  have hY : ‖(Y.history j).2‖ ≤ a / 8 := by
    simpa only [Y, T, Item5PrescribedExpansion.routeBScale,
      Item5PrescribedExpansion.withoutLocalMass, one_pow, mul_one]
      using (hPhys hbase β hβ hb x y hx j).2.1
  have hDiff : ‖(X.history j).2 - (Y.history j).2‖ ≤ a / 8 := calc
    _ ≤ H * d * decay (1/32)^j := by
      have h := hHist hbase β hβ hb x y hx b c V hfin ell j
      linarith only [h, norm_nonneg ((X.history j).1 - (Y.history j).1),
        norm_nonneg (X.outgoing j - Y.outgoing j)]
    _ ≤ (a / 8) * decay (1/32)^j :=
      mul_le_mul_of_nonneg_right hPrice (pow_nonneg (decay_pos _).le _)
    _ ≤ a / 8 := mul_le_of_le_one_right (by positivity) (hMemory j)
  refine ⟨?_, by linarith only [hY, ha]⟩
  calc
    _ = ‖(X.history j).2 - (Y.history j).2 + (Y.history j).2‖ := by rw [sub_add_cancel]
    _ ≤ ‖(X.history j).2 - (Y.history j).2‖ + ‖(Y.history j).2‖ := norm_add_le _ _
    _ ≤ a / 4 := by linarith only [hDiff, hY]

end TiltedIsing.Impl.RG.Weak51
