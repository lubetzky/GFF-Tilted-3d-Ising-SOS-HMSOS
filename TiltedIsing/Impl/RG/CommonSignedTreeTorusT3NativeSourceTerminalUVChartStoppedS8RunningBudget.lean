-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8InitialTaylor
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWideRunning
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped ENNReal Topology

local instance stoppedS8RunningBudgetOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The selected initial coefficients yield the running planar word bound at
the sampled calculus weights, on a support-indexed disc uniform in the point. -/
theorem s8Stopped_runningBudget_of_receiverGuards_and_sampledCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (C : JetFlowConstants) (hκS : C.κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ)
    {Cpoint : ℝ} (hCpoint : 0 < Cpoint)
    {σ : NNReal} (hσ : 0 < σ) {B : ℝ≥0∞} (hB : B < ⊤)
    (hMarked : ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree σ ≤ B) :
    ∃ A L : ℝ, 0 < A ∧ 0 < L ∧
    ∀ {R U₀ B₀ : ℝ} (hR : 0 < R), R < σ → L * R ≤ 1 / 4 → 0 ≤ B₀ →
    A * (L * R) / (1 - L * R) ≤ B₀ →
    ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (c : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm c
    (∀ k, |T.normalization.z k| ≤ 1 / 100) →
    (∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) C.κ
      (infraredScale T.native.shell j) C.c₁ C.cΓ) →
    (∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight C.κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order))) →
    let radius (E : Finset CoefficientRgEdge) : NNReal := ⟨R / ((E.card : ℝ) + 1),
      div_nonneg hR.le (add_nonneg (Nat.cast_nonneg _) zero_le_one)⟩
    let s := infraredScale T.native.shell
    let θ₀ := (Cpoint / C.c₁) * s 0
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    let u (j : ℕ) := ((U j).normAt C.κ C.ρ (s j)).toReal
    let δ (j : ℕ) (E : Finset CoefficientRgEdge) :=
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        (F := E) j
    let series (j : ℕ) := ∀ E n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t => δ j E t n α x) p 0 (radius E)
    let reserve := 2 * C.ρ * Real.sqrt (s 0) / min 1 T.fieldWeight.val
    let t := R / (σ : ℝ)
    (C.c₁ / C.cΓ) / 2 * (U₀ + θ₀ * B₀) ≤ 1 / 160 →
    (4 * (firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ).toReal / s 0) *
      (reserve ^ 2 / (1 - reserve)) * (t / (1 - t)) ≤ B₀ →
    (∀ j, (U j).FiniteAt C.κ C.ρ (s j) ∧ u j ≤ U₀ ∧ (C.c₁ / C.cΓ) * u j ≤ 1 / 4) →
    ∀ j, series j ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ) ^ j * B₀ := by
  obtain ⟨A, L, hA, hL, hInitial⟩ :=
    s8Stopped_initialTaylor_of_receiverGuards_and_markedBudget hShort hG hσ hB hMarked
  obtain ⟨_, _, _, _, _, _, _, _, _, hNumerical, _⟩ := hShort.analytic
  have hDegree : 2 * S.ρ * Real.sqrt S.s.val / min 1 S.markDegree.val < 1 :=
    hNumerical.activities.2.2.2.1
  refine ⟨A, L, hA, hL, ?_⟩
  intro R U₀ B₀ hR hRσ hLR hB₀ hSeedMass
  filter_upwards [hInitial, hMarked] with β hInitial hMarked
  intro Nseed p hm c T hz G hPoint radius s θ₀ U u δ series reserve t
    hSmall hAux hU
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hScale : s 0 = S.s.val / 2 := T.nativeScale_zero_eq
  have hs : s 0 ≤ S.s.val := hScale.le.trans (half_le_self S.s.property.le)
  have hRoot : Real.sqrt (s 0) ≤ Real.sqrt S.s.val := Real.sqrt_le_sqrt hs
  have hSpace : C.κ * Real.sqrt (s 0) ≤ T.spatialWeight.val := by
    have hBound := mul_le_mul hκS hRoot (Real.sqrt_nonneg _) S.κ.property.le
    have hMargin := hG.spatialMargin
    change _ ≤ S.A.val
    have hNonneg := mul_nonneg S.κ.property.le (Real.sqrt_nonneg S.s.val)
    linarith only [hBound, hMargin, hNonneg]
  have hFermion : reserve < 1 := by
    have hNum : 2 * C.ρ * Real.sqrt (s 0) ≤ 2 * S.ρ * Real.sqrt S.s.val :=
      mul_le_mul (mul_le_mul_of_nonneg_left hρS (by norm_num)) hRoot
        (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) ((show (0 : ℝ) ≤ 2 by norm_num).trans S.rho))
    exact (div_le_div_of_nonneg_right hNum
      (le_min zero_le_one S.markDegree.property.le)).trans_lt hDegree
  obtain ⟨hSeries, hWords⟩ := hInitial p hm c
  have hStock := T.runningSourceFieldDifference_sevenSixths_of_geometricSeed_and_wideCaps
    C hz σ hσ ((hMarked p).trans_lt hB) hCpoint G hPoint hA hL hR hRσ hLR (U₀ := U₀) hB₀ hSeedMass
  exact hStock hSmall hSpace (hs.trans hG.scale_le_one) hFermion hAux hU hSeries
    (fun hm E e => hWords C.κ_pos.le hκS hρ.le hρS (Nat.pos_of_ne_zero hm) e)

end TiltedIsing.Impl.RG.Packet3
