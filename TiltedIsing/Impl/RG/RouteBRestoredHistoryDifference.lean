-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedCausalFlowCaps
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredOrdinaryFlow
public import TiltedIsing.Impl.RG.HeightCovarianceStopped
import TiltedIsing.Impl.RG.C3OrdinaryHistoryMark
import TiltedIsing.Impl.RG.DensityPhysicalShortLagHistory

/-! # The signed ordinary history price for the restored Route B run -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The real stopped history mark gives the complex Item 5 history bound
on the restored reference and physical expansions. The incoming ratio
uses the same outgoing mark at the previous scale. -/
theorem packet8RouteB_restoredHistoryDifference_of_realMark
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {ρ σ : ℝ} (J : Packet8StoppedReferenceAt T.native ρ σ) (hρ : 0 < ρ)
    (C : JetFlowConstants) {B M K cPlanar Cp L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hFlow : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (b : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) :
    let D := T.native
    let R := packet7C3ReferenceDensityHistory D J.inverse ρ hρ J.field_pos
    let g := J.inverse T.quarticLimit
    let A := movingNativeChart T.outer
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)
    let Y := packet8NativeRunYPhysical T
    |g| < ρ →
    (∀ j, (packet7C3Quartic D g j).im = 0) →
    (∀ j, |T.history.lambda j - R.quartic g j| +
      |T.normalization.z (j + 1) - ((R.field g (j + 2)).val / (R.field g (j + 1)).val - 1)|
        ≤ L * (2 : ℝ) ^ (-(j : ℝ) / 8)) →
    ∀ j, ‖(X.history j).1 - (Y.history j).1‖ + ‖(X.history j).2 - (Y.history j).2‖ +
      ‖X.outgoing j - Y.outgoing j‖ ≤ (3 * (B * d) + L + L / decay (1/8)) * decay (1/32)^j := by
  intro D R g A X Y hg hReal hMark j
  obtain ⟨⟨κ, η, O, _, _, hO, hd, hHistory, _⟩, _, hRatio, _⟩ := hFlow
  have hField (n : ℕ) : 0 < (packet7C3Field D g n).re ∧ (packet7C3Field D g n).im = 0 := ⟨J.field_pos g hg n, J.field_real g hg n⟩
  have hRealMark (n : ℕ) :
      ‖packet7C3Quartic D g n - (T.history.lambda n : ℂ)‖ +
      ‖nativeStepRatio D g (n+1) - (T.normalization.z (n+1) : ℂ)‖ ≤
        L * (2 : ℝ) ^ (-(n : ℝ) / 8) := by
    rw [packet8_nativeOrdinaryMark_complex_of_real D g _ _ hReal hField]
    have hQuot := packet7C3ReferenceDensityHistory_field_succ_div_sub_one D J.inverse hρ
      J.field_pos hg (J.field_real g hg) (n+1)
    change (R.field g (n + 2)).val / (R.field g (n + 1)).val - 1 = _ at hQuot
    have hn := hMark n
    rw [hQuot] at hn
    simpa only [R, packet7C3ReferenceDensityHistory, ite_eq_left hg] using hn
  have hPrices := p8YPhysical_historyDifference_of_orientedMark T hT O hB hL hO hd hHistory
    (fun n => by rw [Complex.norm_real, Real.norm_eq_abs]; exact (hRatio n).trans (by norm_num))
    b g c V hfin hRealMark j
  have hDecay : decay (1/8)^j ≤ decay (1/32)^j :=
    pow_le_pow_left₀ (decay_pos _).le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) j
  exact hPrices.trans (mul_le_mul_of_nonneg_left hDecay (by
    have hd₀ := O.dBeta_pos.le.trans hd
    positivity [decay_pos (1/8 : ℝ)]))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
