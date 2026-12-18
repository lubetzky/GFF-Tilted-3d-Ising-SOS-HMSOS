-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSelection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceInitial

import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped ENNReal Topology

local instance stoppedS8InitialTaylorOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Keep the positive source radius and geometric running-word bounds from
the selected correction shell. The constants precede the selected point
and all finite source supports. -/
theorem s8Stopped_initialTaylor_of_receiverGuards_and_markedBudget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    {σ : NNReal} (hσ : 0 < σ) {B : ℝ≥0∞} (hB : B < ⊤)
    (hMarked : ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree σ ≤ B) :
    ∃ A L : ℝ, 0 < A ∧ 0 < L ∧ ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (c : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm c
    let s := infraredScale T.native.shell 0
    (∀ (E : Finset CoefficientRgEdge) n a z, ∃ series,
      HasFPowerSeriesOnBall (𝕜 := ℂ) (fun X : CoefficientRgFiniteSource E =>
        T.sourceField X n a z) series 0 (ENNReal.ofReal (1 / (2 * L * ((E.card : ℝ) + 1))))) ∧
    ∀ {κ ρ : ℝ}, 0 ≤ κ → κ ≤ S.κ.val → 0 ≤ ρ → ρ ≤ S.ρ →
    ∀ {m : ℕ}, 0 < m → ∀ {E : Finset CoefficientRgEdge} (e : Fin m → E),
      let row (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight κ ρ s
        (Subtype.val ∘ e) z * ‖coefficientRgSourceTaylorReadout
          (fun X => T.sourceField X z.1.val (fun j => (z.2 j).1) (fun j => (z.2 j).2)) e‖
      Summable row ∧ (∑' z, row z) ≤ A * L ^ m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hNumerical, _⟩ := hShort.analytic
  have hDegree : 2 * S.ρ * Real.sqrt S.s.val / min 1 S.markDegree.val < 1 :=
    hNumerical.activities.2.2.2.1
  obtain ⟨Ci,Cg,Cp,hCi,hCg,hGram,hShell⟩ := hG.correctionShell
  have hρ : 0 < S.ρ := (by norm_num : (0 : ℝ) < 2).trans_le S.rho
  let η := S.A.val - 2 * S.κ.val * Real.sqrt S.s.val
  have hη : 0 < η := sub_pos.mpr hG.spatialMargin
  let t := Real.sqrt Cg / S.ρ
  let lam := Ci / Cg
  let x₀ := 1 / (4 * (lam + 1))
  let dMax := 2 * S.ρ * Real.sqrt S.s.val / min 1 S.markDegree.val
  have ht : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) hρ.le
  have hlam : 0 ≤ lam := div_nonneg hCi.le hCg.le
  have hx₀ : 0 < x₀ := by dsimp only [x₀]; positivity
  have hNum : lam * x₀ ≤ 1 / 4 := by
    dsimp only [x₀]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hdMax : 0 ≤ dMax :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ.le) (Real.sqrt_nonneg _))
      (le_min zero_le_one S.markDegree.property.le)
  have htMax : t ≤ 1/16 := by
    dsimp only [t]
    apply (div_le_iff₀ hρ).2
    linarith only [hGram]
  have hSqrt : 1 / Real.sqrt 2 ≤ (23/32 : ℝ) := by
    have hs : (32/23 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hp := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
    rw [div_le_iff₀ hp]
    linarith only [hs]
  obtain ⟨A, L, hA, hL, hInitial⟩ :=
    Packet8NativeTrajectoryAt.sourceField_initialTaylor_of_outerCaps
      S.s.property hdMax hDegree hx₀ hlam ht hNum B hB S.markDegree σ hσ
  let C := 16 * (1 + 4 / η^2 + 24 / η^4) * (S.s.val^2)⁻¹ +
    (6 * S.ρ^2 + S.ρ^4) * S.Y
  have hExp : Tendsto (fun β : ℝ => Real.exp (-S.cd.val * β ^ (2/5 : ℝ))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop S.cd.property)
    simpa only [Function.comp_def, neg_mul] using h
  have hSmall : Tendsto (fun β : ℝ => C * coefficientRgMovingScale S.Cd S.cd β) atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, Real.rpow_eq_pow, mul_zero] using
      (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := S.Cd.val)).mul hExp)
  refine ⟨A, L, hA, hL, ?_⟩
  filter_upwards [(tendsto_order.mp hSmall).2 x₀ hx₀, hMarked] with β hSmall hMarked
  intro Nseed p hm c T s
  have hd : 0 ≤ coefficientRgMovingScale S.Cd S.cd β := mul_nonneg S.Cd.property.le (Real.exp_nonneg _)
  have hOuter := T.outerInput_norm_le_of_markedZero S.κ hη hρ.le hG.degree_le hd
    hG.scale_le_one (show 2 * S.κ.val * Real.sqrt S.s.val + η ≤ S.A.val by dsimp only [η]; linarith)
    p.tuned
  have hOrd : T.outerInput.normAt S.κ.val S.ρ (infraredScale T.outer.shell 0) ≤ ENNReal.ofReal x₀ :=
    hOuter.trans (ENNReal.ofReal_le_ofReal hSmall.le)
  obtain ⟨⟨G⟩,hPoint⟩ := hShell p.i p.y
  have hScale : infraredScale T.outer.shell 0 = S.s.val := T.outerScale_zero_eq
  obtain ⟨hSeries, hWords⟩ := hInitial T hρ G hPoint
    (by
      rw [hScale]
      change S.κ.val * Real.sqrt S.s.val ≤ S.A.val
      have hn := mul_nonneg S.κ.property.le (Real.sqrt_nonneg S.s.val)
      linarith only [hG.spatialMargin, hn])
    (hScale.symm ▸ hG.scale_le_one) hOrd (hMarked p)
    (by change 1 / Real.sqrt 2 + t ≤ 4/5; linarith only [hSqrt, htMax])
    (by change 1 / Real.sqrt 2 + 4*t ≤ 1; linarith only [hSqrt, htMax])
    hScale.ge (by rw [hScale]) le_rfl le_rfl
  refine ⟨hSeries, ?_⟩
  intro κ ρ' hκ hκS hρ' hρS m hm E e row
  let major (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight S.κ.val S.ρ s
    (Subtype.val ∘ e) z * ‖coefficientRgSourceTaylorReadout
      (fun X => T.sourceField X z.1.val (fun j => (z.2 j).1) (fun j => (z.2 j).2)) e‖
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hLe (z : SourceRGFixedMarkWord) : row z ≤ major z := by
    simp only [row, major, sourceRGFixedMarkWordWeight, sourceRGFixedMarkOutgoingWeight]
    gcongr
  have hNonneg (z : SourceRGFixedMarkWord) : 0 ≤ row z := by
    simp only [row, sourceRGFixedMarkWordWeight, sourceRGFixedMarkOutgoingWeight]
    positivity
  obtain ⟨hSum, hBound⟩ := hWords hm e
  have hSummable : Summable row := hSum.of_nonneg_of_le hNonneg hLe
  exact ⟨hSummable, (hSummable.tsum_le_tsum hLe hSum).trans hBound⟩

end TiltedIsing.Impl.RG.Packet3
