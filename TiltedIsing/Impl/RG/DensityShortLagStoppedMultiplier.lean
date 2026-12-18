-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagInitialRatio
public import TiltedIsing.Impl.RG.DensityShortLagStoppedHistory
public import TiltedIsing.Impl.RG.RouteBCurvatureScaleCap
public import TiltedIsing.Impl.RG.RouteBItem5PreselectionFloor
import TiltedIsing.Impl.Reference.W4OrdinarySeedCap
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps
import all TiltedIsing.Impl.RG.AtomicDensityStoppedAssembly
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import all TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsAlignmentOn
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference GMT17Printed Packet7R1
open scoped Topology

private theorem shortLag_ratios_small_of_prices
    {a B H d δ : ℝ} {u v : ℂ} (ha : 0 < a) (hB : 0 < B) (hH : 0 < H)
    (hδ : 0 ≤ δ) (hδd : δ ≤ d)
    (hd : d ≤ min (Real.sqrt (a / (8 * B))) (a / 8 / H))
    (hv : ‖v‖ ≤ B * δ^2) (huv : ‖u - v‖ ≤ H * d) :
    ‖v‖ ≤ a/8 ∧ ‖u‖ ≤ a/4 := by
  have hsq := pow_le_pow_left₀ hδ (hδd.trans (hd.trans (min_le_left ..))) 2
  rw [Real.sq_sqrt (by positivity : 0 ≤ a / (8 * B))] at hsq
  have hv' : ‖v‖ ≤ a / 8 := by
    refine hv.trans ((mul_le_mul_of_nonneg_left hsq hB.le).trans_eq ?_)
    field_simp [hB.ne']
  have hu' := huv.trans ((mul_comm H d) ▸ (le_div_iff₀ hH).mp (hd.trans (min_le_right ..)))
  refine ⟨hv', ?_⟩
  have h := norm_sub_le (u - v) (-v)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
  linarith only [h, hu', hv']

private theorem shortLag_shells_at_half_preselection_prices
    {W : CoefficientRgCompactLiquidWeightSet} {s : {v : ℝ // 0 < v}} {b : ℝ}
    (sp : P188.Pos) (P : VacuumPacketOneMember W sp.val s b)
    (hScale : s.val ≤ (packet8RouteBCurvatureScaleCap sp).val)
    (u q i g₀ : P188.Pos) :
    let prices := packet8RouteBItem5PricesAt sp u q i g₀
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ k, let D := packet7C3SelectedChart P k
      (∀ j v, ‖v‖ ≤ a → SourceRGShellBounds D j prices.2.2.val (prices.1.val/2) (prices.2.1.val/2)
        (criticalComplexShells D (fun _ => v) true j)) ∧
      ∀ z : ℕ → ℂ, (∀ j, ‖z j‖ ≤ a) → ∀ j,
        let μ := ‖(infraredScale D.shell j : ℂ) / criticalComplexCumulativeNormalization z (j - 1)‖
        SourceRGShellBounds D j prices.2.2.val (prices.1.val/2) (prices.2.1.val/2)
          (fun w p => (μ : ℂ)⁻¹ * (criticalComplexShells D z false j w p -
            criticalComplexShells D z true j w p)) := by
  intro prices
  let U := routeB_curvatureShells_on_compactNativeCharts sp.val sp.property
  let a₀ := U.choose
  let S := U.choose_spec
  let K := S.choose_spec
  let I := K.choose_spec
  let G := I.choose_spec
  let C := G.choose_spec
  obtain ⟨ha₀, _, _, _, _, _, hShell⟩ := C.choose_spec
  have hκRate : prices.2.2.val ≤ K.choose := (min_le_right _ _).trans (min_le_left _ _)
  have hLine : I.choose ≤ prices.1.val / 2 := by
    dsimp only [prices, packet8RouteBItem5PricesAt, U, S, K, I]
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      (le_max_right i.val I.choose)
  have hGram : max G.choose C.choose ≤ prices.2.1.val / 2 := by
    dsimp only [prices, packet8RouteBItem5PricesAt, U, S, K, I, G, C]
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      (le_max_right g₀.val (max G.choose C.choose))
  let a := min a₀ (1/2)
  refine ⟨a, lt_min ha₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro k D
  obtain ⟨hLin, hCurv⟩ := hShell P hScale k.1 k.2
  refine ⟨?_, ?_⟩
  · intro j v hv
    obtain ⟨⟨hs, ⟨ctrl⟩⟩, hm⟩ := sourceRGShellBounds_kappa_mono
      (hLin j v (hv.trans (min_le_left ..))) prices.2.2.property.le hκRate
    exact ⟨⟨hs, ⟨ctrl.monoConst hLine ((le_max_left _ _).trans hGram)⟩⟩, hm⟩
  · intro z hz j
    have hCurvature := (hCurv z (fun n => (hz n).trans (min_le_left ..)) j).1
    obtain ⟨⟨hs, ⟨ctrl⟩⟩, hm⟩ :=
      sourceRGShellBounds_kappa_mono hCurvature prices.2.2.property.le hκRate
    have hCausal := (show SourceRGShellBounds _ _ prices.2.2.val (prices.1.val/2) (prices.2.1.val/2) _ from
      ⟨⟨hs, ⟨ctrl.monoConst hLine ((le_max_right _ _).trans hGram)⟩⟩, hm⟩)
    have hSame : criticalComplexShells D (fun _ => z j) true j =
        criticalComplexShells D z true j := by
      funext w p
      simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true]
    rw [← hSame]
    exact hCausal

/-- The same stopped members supply the compact linear multiplier disc,
the normalized curvature, and the linear ratio difference including the
UV shell. The constants are outside the cold cutoff. -/
theorem packet8_shortLagMultiplierPrices_on_stoppedSelection
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hMark : Packet8C3OrdinaryHistoryMarkOn P)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    (hCap : P.hRun.selection.s.val ≤ (packet7C3SelectedR0WithIncrementRate_of_proposition10
      P.hRun.support.val P.hRun.support.property hPrinted).choose_spec.2.choose)
    (hCurvCap : P.hRun.selection.s.val ≤ (packet8RouteBCurvatureScaleCap P.hRun.support).val)
    (u q i g₀ : P188.Pos) :
    let prices := packet8RouteBItem5PricesAt P.hRun.support u q i g₀
    let κ := prices.2.2.val
    let c₁ := prices.1.val / 2
    let cΓ := prices.2.1.val / 2
    ∃ a H : ℝ, 0 < a ∧ a < 1 ∧ 0 < H ∧
      Packet8AtomicEventuallyOn P fun {β x y _ hx} A J =>
        let T := A.trajectory
        let D := T.native
        let g := J.inverse T.quarticLimit
        let z j := (T.normalization.z j : ℂ)
        let d := P.nativeScale β ⟨(x, y), hx⟩
        ∀ j,
          ‖z j‖ ≤ a / 4 ∧ ‖nativeStepRatio D g j‖ ≤ a / 4 ∧
          ‖nativeStepRatio D g j - z j‖ ≤ H * d * decay (1/8)^j ∧
          (∀ v : ℂ, ‖v‖ ≤ a → SourceRGShellBounds D j κ c₁ cΓ
            (criticalComplexShells D (fun _ => v) true j)) ∧
          let μ := ‖(infraredScale D.shell j : ℂ) / criticalComplexCumulativeNormalization z (j - 1)‖
          SourceRGShellBounds D j κ c₁ cΓ (fun w q => (μ : ℂ)⁻¹ *
            (criticalComplexShells D z false j w q - criticalComplexShells D z true j w q)) := by
  intro prices κ c₁ cΓ
  obtain ⟨a, ha, ha₁, hShell⟩ :=
    shortLag_shells_at_half_preselection_prices P.hRun.support P.hRun.selection.P hCurvCap u q i g₀
  obtain ⟨L, hL, hHistory⟩ :=
    packet8_shortLagHistoryDifference_on_stoppedSelection P hPrinted hQuartic hMark hCaps hCap
  obtain ⟨L₀, hL₀, hInitial⟩ := packet8_shortLagInitialRatio_on_stoppedSelection P hQuartic
  obtain ⟨_, B, _, _, _, _, hB, _, _, _, _, _, hAlong⟩ := hCaps
  obtain ⟨βflow, hFlowAt⟩ := along_stopped P.hRun hAlong
  obtain ⟨A₀, q, hq, hDecay⟩ := P.nativeScale_decay
  let H := max L L₀
  have hH : 0 < H := hL.trans_le (le_max_left _ _)
  let cap := min (Real.sqrt (a / (8 * B))) (a / 8 / H)
  have hcap : 0 < cap := lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity)
  have hCold := (firstBulkRate_tendsto_zero A₀ q hq).eventually (gt_mem_nhds hcap)
  obtain ⟨βcold, hColdAt⟩ := eventually_atTop.mp (hDecay.and hCold)
  refine ⟨a, H, ha, ha₁, hH, ?_⟩
  filter_upwards [eventually_ge_atTop βflow, eventually_ge_atTop βcold, hHistory, hInitial,
    stoppedDensityChartAndCoupling P hQuartic (by norm_num : (0 : ℝ) < 1)] with
      β₀ hβf hβc hHistoryAt hInitialAt hChart
  intro hbase β hβ hb x y hx T D g z d j
  obtain ⟨_, hFlow⟩ := hFlowAt β₀ hβf β hβ hb x y hx
  obtain ⟨⟨κ', ρ', O, _, _, hBound, hd, _, hZ⟩, _⟩ := hFlow
  have hd₀ : 0 ≤ d := O.dBeta_pos.le.trans hd
  obtain ⟨hUpper, hSmall⟩ := hColdAt β (hβc.trans ((le_max_right ..).trans hβ))
  have hdCap : d ≤ cap := (hUpper ⟨(x, y), hx⟩).trans hSmall.le
  have hRatio (k : ℕ) : ‖nativeStepRatio D g k - z k‖ ≤ H * d * decay (1/8)^k := by
    cases k with
    | zero =>
        simpa only [z, T.normalization.z_zero, Complex.ofReal_zero, sub_zero, pow_zero, mul_one]
          using (hInitialAt hbase β hβ hb x y hx).trans
            (mul_le_mul_of_nonneg_right (le_max_right L L₀) hd₀)
    | succ j =>
        exact ((hHistoryAt hbase β hβ hb x y hx).1 (j+1) (Nat.zero_lt_succ j)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left L L₀) hd₀)
            (pow_nonneg (decay_pos _).le _))
  have hSmallPair (n : ℕ) : ‖z n‖ ≤ a / 8 ∧ ‖nativeStepRatio D g n‖ ≤ a / 4 := by
    refine shortLag_ratios_small_of_prices ha hB hH O.dBeta_pos.le hd hdCap ?_ ?_
    · change ‖(T.normalization.z n : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact T.scalar_cap_of_matched O hZ hBound n
    · exact (hRatio n).trans (mul_le_of_le_one_right (mul_nonneg hH.le hd₀)
        (pow_le_one₀ (decay_pos _).le (decay_lt_one (by norm_num)).le))
  obtain ⟨chart, hi, _⟩ := hChart hbase β hβ hb x y hx
  change D = packet7C3SelectedChart P.hRun.selection.P chart at hi
  obtain ⟨hLin, hCurv⟩ := hShell chart
  refine ⟨(hSmallPair j).1.trans (by linarith), (hSmallPair j).2, hRatio j, ?_, ?_⟩
  · intro v hv
    rw [hi]
    exact hLin j v hv
  · rw [hi]
    exact hCurv z (fun n => (hSmallPair n).1.trans (by linarith)) j

end TiltedIsing.Impl.RG.Weak51
