-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagStoppedMultiplier
public import TiltedIsing.Impl.RG.DensityShortLagLinearRatio
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import TiltedIsing.Impl.RG.CoefficientRgUniformSmallOuterCausalShell
import all TiltedIsing.Impl.RG.AtomicDensityStoppedAssembly
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import all TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsAlignmentOn
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference GMT17Printed Packet7R1
open scoped Topology

/-- The two covariance changes at the named Item 5 prices. The linear
comparison carries the native temperature factor, and the curvature
comparison retains the full outer-shell factor for the tagged estimate. -/
theorem packet8_shortLagPairingPrices_on_stoppedSelection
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
    let c₁ := prices.1.val
    let cΓ := prices.2.1.val
    ∃ H > (0 : ℝ), Packet8AtomicEventuallyOn P fun {β x y _ hx} A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      let Z := packet8NativeRunYLinearPairing T
      let Y := packet8NativeRunYPhysical T
      (∀ j, SourceRGShellBounds T.native j κ (c₁ / 2) (cΓ / 2)
        (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j)) ∧
      (∀ j, ∃ a ≥ (0 : ℝ), Z.RelativePairing Y j κ c₁ cΓ 1 a ∧
        a ≤ P.hRun.selection.s.val * decay (1/8)^j) ∧
      ∀ (b : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) hfin,
        let X := routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
          (routeBOrientedTaylorRun (movingNativeChart T.outer) b g c V hfin)
        ∀ j, ∃ a ≥ (0 : ℝ), X.RelativePairing Z j κ c₁ cΓ 1 a ∧
          a ≤ H * d * decay (1/8)^j := by
  intro prices κ c₁ cΓ
  obtain ⟨a, H, ha, ha₁, hH, hPrices⟩ :=
    packet8_shortLagMultiplierPrices_on_stoppedSelection P hPrinted hQuartic hMark hCaps hCap
      hCurvCap u q i g₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hAlong⟩ := hCaps
  obtain ⟨βflow, hFlowAt⟩ := along_stopped P.hRun hAlong
  have hc₁ : 0 < c₁ := prices.1.property
  have hcΓ : 0 < cΓ := prices.2.1.property
  refine ⟨(16/a + 4) * H, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop βflow, hPrices,
    stoppedDensityChartAndCoupling P hQuartic (by norm_num : (0 : ℝ) < 1)] with β₀ hβf hAt hChart
  intro hbase β hβ hb x y hx T g d Z Y
  obtain ⟨hT, _⟩ := hFlowAt β₀ hβf β hβ hb x y hx
  obtain ⟨chart, hChartEq, _⟩ := hChart hbase β hβ hb x y hx
  have hStar : T.native.shell.dStar.val = P.hRun.selection.s.val / 2 := by
    rw [hChartEq, ← packet7W4_selectedChart_infraredScale_zero P.hRun.selection.P chart]
    simp only [infraredScale, pow_zero, div_one]
  let z (j : ℕ) := (T.normalization.z j : ℂ)
  have hBounds j := hAt hbase β hβ hb x y hx j
  have hSmall (j : ℕ) : ‖z j‖ ≤ a / 4 := (hBounds j).1
  have hLin (j : ℕ) (v : ℂ) (hv : ‖v‖ ≤ a) := (hBounds j).2.2.2.1 v hv
  have hLift (j : ℕ) {f : Fin 2 → ℝ × ℝ → ℂ}
      (hf : SourceRGShellBounds T.native j κ (c₁/2) (cΓ/2) f) :
      SourceRGShellBounds T.native j κ c₁ cΓ f := by
    obtain ⟨⟨hs, ⟨ctrl⟩⟩, hm⟩ := hf
    exact ⟨⟨hs, ⟨ctrl.monoConst (by linarith only [hc₁]) (by linarith only [hcΓ])⟩⟩, hm⟩
  have hz (j : ℕ) : |T.normalization.z j| ≤ 1 / 4 := by
    have hn := hSmall j
    change ‖(T.normalization.z j : ℂ)‖ ≤ _ at hn
    rw [Complex.norm_real, Real.norm_eq_abs] at hn
    linarith only [hn, ha₁]
  have hConst (j : ℕ) :
      criticalComplexShells T.native z true j =
        criticalComplexShells T.native (fun _ => z j) true j := by
    funext w p
    simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true]
  refine ⟨fun j => (hConst j).symm ▸ hLin j (z j) ((hSmall j).trans (by linarith)), ?_, ?_⟩
  · intro j
    let G (b : Bool) := criticalCausalShells (criticalHalfCutoff T.native)
      (criticalMatchingShell (criticalHalfCutoff T.native) (adaptedInfraredCutoff T.native 0) b)
      T.normalization.z (criticalCumulativeNormalization T.normalization.z) b j
    let μ := infraredScale T.native.shell j / criticalCumulativeNormalization T.normalization.z (j - 1)
    have hG b : criticalComplexShells T.native z b j = G b :=
      criticalComplexShells_ofReal T.native T.normalization.z T.normalization.z_zero b j
    have hμ := (coefficientRgCausalShell_curvatureFactor_le_geometric T.native.shell
      T.normalization.z (criticalCumulativeNormalization T.normalization.z) rfl
      (fun _ => rfl) j (fun n _ => hz n)).1
    have hμEq : ‖(infraredScale T.native.shell j : ℂ) /
        criticalComplexCumulativeNormalization z (j - 1)‖ = μ := by
      rw [criticalComplexCumulativeNormalization_ofReal, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hμ]
    have hCurv := hLift j (hBounds j).2.2.2.2
    rw [hμEq, hG false, hG true] at hCurv
    have hShell : SourceRGShellBounds T.native j κ c₁ cΓ (G true) := by
      rw [← hG true, hConst j]
      exact hLift j (hLin j _ ((hSmall j).trans (by linarith)))
    have h := packet8NativeRunY_relativePairing_of_curvatureBounds T hT j
      (M := 1) hc₁ hcΓ hShell hCurv
    rw [div_self hcΓ.ne', max_self, one_mul, hStar] at h
    refine ⟨2 * μ, h.1.1, h.1.2, h.2.trans_eq ?_⟩
    ring
  · intro b c V hfin X j
    have h := packet8NativeRunYLinearPairing_relativePairing_of_ratio T hT b g c V hfin j
      (M := 1) ha ha₁ (fun v hv => hLift j (hLin j v hv)) (hBounds j).2.1 (hSmall j)
    refine ⟨(16 / a + 4) * ‖nativeStepRatio T.native g j - z j‖, by positivity, h, ?_⟩
    exact (mul_le_mul_of_nonneg_left (hBounds j).2.2.1 (by positivity)).trans_eq (by ring)

end TiltedIsing.Impl.RG.Weak51
