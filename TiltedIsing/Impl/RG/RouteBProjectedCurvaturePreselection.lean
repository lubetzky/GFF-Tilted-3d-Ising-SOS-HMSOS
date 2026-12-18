-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCurvatureScaleCap
public import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
public import TiltedIsing.Impl.RG.SelectedCausalFlowCaps
import TiltedIsing.Impl.RG.RouteBProjectedDifferenceBudget
import TiltedIsing.Impl.RG.RouteBProjectedHistoryOn
public import TiltedIsing.Impl.RG.RouteBItem5PreselectionFloor
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRatio
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps

public section

namespace TiltedIsing.Impl.RG.Weak51
open Filter Packet3
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology

/-- The stopped curvature bounds at the Item 5 preselection prices. -/
theorem packet8RouteBProjected_curvatureOn_at_preselectionPrices
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    (u q i g : P188.Pos) :
    let prices := packet8RouteBItem5PricesAt P.hRun.support u q i g
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      (P.hRun.selection.s.val ≤ (packet8RouteBCurvatureScaleCap P.hRun.support).val →
        Packet8AtomicEventuallyOn P fun A _ =>
          let T := A.trajectory
          let D := T.native
          let z := fun j => (T.normalization.z j : ℂ)
          let μ := fun j => ‖(infraredScale D.shell j : ℂ) /
            criticalComplexCumulativeNormalization z (j - 1)‖
          (∀ j, ‖z j‖ ≤ a / 4) ∧
          (∀ j v, ‖v‖ ≤ a →
            SourceRGShellBounds D j prices.2.2.val prices.1.val prices.2.1.val (criticalComplexShells D (fun _ => v) true j)) ∧
          ∀ j, 0 < μ j ∧ μ j ≤ D.shell.dStar.val * (2/3 : ℝ)^j ∧
            SourceRGShellBounds D j prices.2.2.val prices.1.val prices.2.1.val (fun w q => (μ j : ℂ)⁻¹ *
              (T.shells j w q - criticalComplexShells D (fun _ => z j) true j w q))) := by
  intro prices
  let h := routeB_curvatureShells_on_compactNativeCharts P.hRun.support.val P.hRun.support.property
  let a₀ := h.choose
  let hScale := h.choose_spec
  let hκ := hScale.choose_spec
  let l := hκ.choose_spec
  let m := l.choose_spec
  let t := m.choose_spec
  let p := t.choose_spec
  let c₁ := l.choose
  let G := m.choose
  let γ := t.choose
  have ha₀ := p.1
  let a := min a₀ (1/2)
  have ha : 0 < a := lt_min ha₀ (by norm_num)
  have hrate : prices.2.2.val ≤ hκ.choose := by
    dsimp [prices, packet8RouteBItem5PricesAt, h, hScale, hκ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hlineHalf : c₁ ≤ prices.1.val / 2 := by
    dsimp [prices, packet8RouteBItem5PricesAt, h, hScale, hκ, c₁, l]
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      (le_max_right i.val l.choose)
  have hline : c₁ ≤ prices.1.val := by
    have hp : 0 < prices.1.val := prices.1.property
    linarith only [hlineHalf, hp]
  have hgramHalf : max G γ ≤ prices.2.1.val / 2 := by
    dsimp [prices, packet8RouteBItem5PricesAt, h, hScale, hκ, G, γ, l, m, t]
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      (le_max_right g.val (max m.choose t.choose))
  have hgram : max G γ ≤ prices.2.1.val := by
    have hp : 0 < prices.2.1.val := prices.2.1.property
    linarith only [hgramHalf, hp]
  refine ⟨a, ha, (min_le_right ..).trans_lt (by norm_num), ?_⟩
  intro hScale
  obtain ⟨C, B, M, K, cPlanar, Cp, hB, _, _, _, _, _, hFlow⟩ := hCaps
  obtain ⟨βflow, hFlowAt⟩ := along_stopped P.hRun hFlow
  obtain ⟨B₀, q, hq, hDecay⟩ := P.nativeScale_decay
  let r := Real.sqrt (a / (4 * B))
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  obtain ⟨βcold, hCold⟩ := eventually_atTop.mp
    (hDecay.and ((firstBulkRate_tendsto_zero B₀ q hq).eventually_le_const hr))
  filter_upwards [eventually_ge_atTop βflow, eventually_ge_atTop βcold,
    routeBSelected_outer_mem_compact_on_stoppedTrace P] with β₀ hβf hβc hChart
  intro hbase β hβ hb x y hx T D z μ
  obtain ⟨i, hi⟩ := hChart hbase β hβ hb x y hx
  have hD : D = physicalNativeShellChart (movingNativeChart (P.hRun.selection.P.O i.1 i.2)) :=
    congrArg physicalNativeShellChart hi
  have hT := (hFlowAt β₀ hβf β hβ hb x y hx).2
  obtain ⟨_, _, O, _, _, hBounds, hdO, _, hNorm⟩ := hT.1
  obtain ⟨hUpper, hSmall⟩ := hCold β (hβc.trans ((le_max_right ..).trans hβ))
  have hPrice : B * (P.nativeScale β ⟨(x,y), hx⟩)^2 ≤ a / 4 := by
    have hd : 0 ≤ P.nativeScale β ⟨(x,y), hx⟩ := O.dBeta_pos.le.trans hdO
    have hsq := pow_le_pow_left₀ hd ((hUpper ⟨(x,y), hx⟩).trans hSmall) 2
    have h := mul_le_mul_of_nonneg_left hsq hB.le
    rw [show r ^ 2 = a / (4 * B) from Real.sq_sqrt (by positivity)] at h
    have he : B * (a / (4 * B)) = a / 4 := by field_simp
    rwa [he] at h
  have hz (j : ℕ) : ‖z j‖ ≤ a / 4 := by
    change ‖(T.normalization.z j : ℂ)‖ ≤ a / 4
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (T.scalar_cap_of_matched O hNorm hBounds j).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ O.dBeta_pos.le hdO 2) hB.le).trans hPrice)
  have hza (j : ℕ) : ‖z j‖ ≤ a₀ := (hz j).trans
    ((by linarith only [ha] : a / 4 ≤ a).trans (min_le_left ..))
  obtain ⟨hL, hC⟩ := p.2.2.2.2.2.2 P.hRun.selection.P hScale i.1 i.2
  refine ⟨hz, ?_, ?_⟩
  · intro j v hv
    rw [hD]
    obtain ⟨⟨hs, ⟨G'⟩⟩, hm⟩ := sourceRGShellBounds_kappa_mono
      (hL j v (hv.trans (min_le_left ..))) prices.2.2.property.le hrate
    exact ⟨⟨hs, ⟨G'.monoConst hline (le_max_left _ _ |>.trans hgram)⟩⟩, hm⟩
  · intro j
    have h := hC z hza j
    rw [← hD] at h
    have hShell := T.shells_eq_criticalComplexShells z j rfl (fun _ _ _ => rfl)
    rw [hShell]
    obtain ⟨⟨hs, ⟨G'⟩⟩, hm⟩ :=
      sourceRGShellBounds_kappa_mono h.1 prices.2.2.property.le hrate
    exact ⟨h.2.1, h.2.2, ⟨⟨hs, ⟨G'.monoConst hline
      ((le_max_right _ _).trans hgram)⟩⟩, hm⟩⟩

end TiltedIsing.Impl.RG.Weak51
