-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagWardRealStops
public import TiltedIsing.Impl.RG.DensityShortLagWardTerminalTests
public import TiltedIsing.Impl.RG.DensityWardComplexSelectedTerminal
public import TiltedIsing.Impl.RG.DensityWardUVMarkHolomorphy
import TiltedIsing.Impl.RG.DensityWardComplexShellGuards
import TiltedIsing.Impl.RG.SharpTwoEdgeWardReferenceBridge
import Mathlib.Tactic

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference
open GMT17Printed GMT20Parameters Packet7R1 TwoBlock WardMerger

/-- The signed tested shell limits feed both the complex terminal sum and
the real Ward equality on one disc for the selected chart family. -/
theorem packet8_shortLagWardTests_of_selectedShellLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Proposition10Input)
    (hVacCap : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hCarryCap : s.val ≤ (selectedNativeAllDepthComparison_of_proposition10 support hsupport hPrinted).choose)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (i₀ : W.weights × DressedSourceParameter s.val b) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ d > 0, ∀ {r R : ℝ}, 0 < r → r ≤ d →
    let I := W.weights × DressedSourceParameter s.val b
    let D := packet7C3SelectedChart P
    let G i := packet7C3Parameters (D i)
    ∀ (uv A : I → ℤˣ → ℂ → (ℝ × ℝ) → ℂ) (S : I → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ),
    (∀ i w (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
      let χ : ℝ := ((w : ℤˣ) : ℤ)
      ∀ g, (∫ p, φ p • (A i w g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p))) =
        packet7C3WardTestedPlaneValue (D i) ((G i).toWard 0) w w (fun p => (φ p : ℂ)) g) →
    (∀ i w (J₁ J₂ : (ℝ × ℝ) → ℂ), HasCompactSupport J₁ → HasCompactSupport J₂ →
      let φ p := J₁ ((G i).chart (-p)) * J₂ ((G i).chart p)
      Continuous φ → HasCompactSupport φ →
      ∀ g ∈ ball (0 : ℂ) r, Tendsto (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
        scalarPart (packet7C3WardZeroStopWeights (D i) g L.val N w w J₁ J₂).1.mixedLog)
        atTop (𝓝 (∫ p, φ p * uv i w g p))) →
    (∀ i w (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
      ∀ (J₁ J₂ : (ℝ × ℝ) → ℂ), ContDiff ℝ ∞ J₁ → ContDiff ℝ ∞ J₂ →
        HasCompactSupport J₁ → HasCompactSupport J₂ → tsupport J₂ ⊆ ball 0 R \ {0} →
        (∀ p, J₁ (-p) * J₂ p = (φ p : ℂ)) →
        let a₁ L := packet7C3WardPeriodizedFourier (D i) L (J₁ ∘ (G i).chartInv)
        let a₂ L := packet7C3WardPeriodizedFourier (D i) L (J₂ ∘ (G i).chartInv)
        ∀ g ∈ ball (0 : ℂ) r, ∀ j, Integrable (fun p => φ p • S i w g j p) ∧
          Tendsto (fun L : ℝ => packet7C3WardTestedShellScalar (D i) g L w w (a₁ L) (a₂ L) j)
            atTop (𝓝 (∫ p, φ p • S i w g j p))) →
    Packet8ShortLagTerminalTests r R S ∧ Packet8ShortLagRealWard R r uv A S := by
  obtain ⟨v, hv, hVac⟩ :=
    (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose_spec.2 P hVacCap
  obtain ⟨a, ha, hAnalytic⟩ := selectedTestedWardTerminal_eventually_analyticOnNhd_of_proposition10
    P hsupport hPrinted hVacCap hCarryCap i₀
  obtain ⟨b₀, hb₀, hBound⟩ := selectedWardComplexTerminal_halfRate_of_smoothCompactProfiles
    P hRate v hv (fun i g hg => (hVac i).1 g (mem_ball_zero_iff.mpr hg))
  obtain ⟨c, hc, hGuard⟩ :=
    testedWardComplexShell_guards_on_selectedDisc_of_proposition10 P hsupport hPrinted hVacCap i₀
  obtain ⟨e, he, hStops⟩ := selectedWardTerminal_volume_of_prefix_and_shellLimits P i₀ ε hε hsmall
  obtain ⟨f, hf, hReal⟩ := packet8_shortLagRealWard_of_selectedPrefix_and_shellLimits P i₀ ε hε hsmall
  let d := min (min a b₀ / 2) (min c (min v (min e f)))
  have hd : 0 < d := lt_min (half_pos (lt_min ha hb₀)) (lt_min hc (lt_min hv (lt_min he hf)))
  refine ⟨d, hd, ?_⟩
  intro r R hr hrd I D G uv A S hWard hUV hShell
  have hr₂ : 2*r ≤ min a b₀ := by
    linarith [hrd.trans (min_le_left (min a b₀ / 2) (min c (min v (min e f))))]
  have hSub (u : ℝ) (hu : d ≤ u) : ball (0 : ℂ) r ⊆ ball 0 u := ball_subset_ball (hrd.trans hu)
  have hRealSub (g : ℝ) (hg : |g| < r) : (g : ℂ) ∈ ball 0 r :=
    mem_ball_zero_iff.mpr (by simpa using hg)
  have hRealGuard i (g : ℝ) (hg : |g| < r) :
      (∀ k, ‖nativeStepRatio (D i) (g : ℂ) k‖ < 1) ∧
        (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum (D i) (g : ℂ) L k ≠ 0) := by
    have hg' := hSub v (by dsimp [d]; simp) (hRealSub g hg)
    exact ⟨fun k => ((hVac i).1 g hg' k).trans_lt (by norm_num),
      fun k => ((hVac i).2 k).mono fun _ h => h g hg'⟩
  have hTests i w (φ : (ℝ × ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hCompact : HasCompactSupport φ)
      (hSupport : tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0})
      (J₁ J₂ : (ℝ × ℝ) → ℂ) (hJ₁ : ContDiff ℝ ∞ J₁) (hJ₂ : ContDiff ℝ ∞ J₂)
      (hc₁ : HasCompactSupport J₁) (hc₂ : HasCompactSupport J₂)
      (hSupp : tsupport J₂ ⊆ ball 0 R \ {0}) (hRead : ∀ p, J₁ (-p) * J₂ p = (φ p : ℂ)) :
      let K₁ := J₁ ∘ (G i).chartInv
      let K₂ := J₂ ∘ (G i).chartInv
      let a₁ L := packet7C3WardPeriodizedFourier (D i) L K₁
      let a₂ L := packet7C3WardPeriodizedFourier (D i) L K₂
      let T L H g := packet7C3WardTestedTerminalScalar (D i) g L w w (a₁ L) (a₂ L) H
      (∀ g ∈ ball (0 : ℂ) r, Tendsto (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
        scalarPart (packet7C3WardZeroStopWeights (D i) g L.val N w w K₁ K₂).1.mixedLog)
        atTop (𝓝 (∫ p, φ p • uv i w g p))) ∧
      (∃ M ≥ (0 : ℝ), ∀ H, ∀ᶠ L : ℝ in atTop,
        AnalyticOnNhd ℂ (T L H) (ball 0 (2*r)) ∧ ∀ g ∈ ball (0 : ℂ) (2*r), ‖T L H g‖ ≤ M * q^H) ∧
      ∀ H (g : ℝ), |g| < r → Tendsto (fun L : ℝ => T L H g) atTop
        (𝓝 (packet7C3WardTestedPlaneValue (D i) ((G i).toWard 0) w w (fun p => (φ p : ℂ)) g -
          (∫ p, φ p • uv i w g p) - ∑ j ∈ Finset.range H, ∫ p, φ p • S i w g j p)) := by
    intro K₁ K₂ a₁ a₂ T
    have hInv : (G i).chartCLE.symm = (G i).chartInv := by
      funext x
      apply (G i).chartCLE.injective
      rw [ContinuousLinearEquiv.apply_symm_apply, GMT20Parameters.chartCLE_apply, GMT20Parameters.chart_chartInv]
    have hcInv : ContDiff ℝ ∞ (G i).chartInv := hInv ▸ (G i).chartCLE.symm.contDiff
    have hK₁ : HasCompactSupport K₁ := by
      dsimp only [K₁]
      rw [← hInv]
      exact hc₁.comp_homeomorph (G i).chartCLE.symm.toHomeomorph
    have hK₂ : HasCompactSupport K₂ := by
      dsimp only [K₂]
      rw [← hInv]
      exact hc₂.comp_homeomorph (G i).chartCLE.symm.toHomeomorph
    have hTest (p : ℝ × ℝ) : K₁ ((G i).chart (-p)) * K₂ ((G i).chart p) = (φ p : ℂ) := by
      simpa only [K₁, K₂, Function.comp_apply, GMT20Parameters.chartInv_chart] using hRead p
    have hCont : Continuous (fun p : ℝ × ℝ => (φ p : ℂ)) :=
      Complex.continuous_ofReal.comp hφ.continuous
    have hComp : HasCompactSupport (fun p : ℝ × ℝ => (φ p : ℂ)) := by
      apply hCompact.mono
      intro p hp hz
      exact hp (by simp [hz])
    have hZero : φ 0 = 0 := by
      by_contra h
      exact (hSupport (subset_tsupport φ h)).2 (Set.mem_singleton 0)
    have hUV' := hUV i w K₁ K₂ hK₁ hK₂
    dsimp only at hUV'
    rw [funext hTest] at hUV'
    have hUV'' (g : ℂ) (hg : g ∈ ball (0 : ℂ) r) :
        Tendsto (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
          scalarPart (packet7C3WardZeroStopWeights (D i) g L.val N w w K₁ K₂).1.mixedLog)
          atTop (𝓝 (∫ p, φ p • uv i w g p)) := by
      have hIntegral :
          (∫ p, K₁ ((G i).chart (-p)) * K₂ ((G i).chart p) * uv i w g p) =
            ∫ p, φ p • uv i w g p :=
        integral_congr_ae (Eventually.of_forall fun p => by
          dsimp only
          rw [hTest, Complex.real_smul])
      exact hIntegral ▸ hUV' hCont hComp g hg
    obtain ⟨M, hM, hPrice⟩ := hBound i w w K₁ K₂ (hJ₁.comp hcInv) (hJ₂.comp hcInv) hK₁ hK₂
    refine ⟨hUV'', ⟨M, hM, fun H => ?_⟩, ?_⟩
    · filter_upwards [hAnalytic i w w K₁ K₂ hK₁ hK₂ H, hPrice H] with L hAL hPL
      exact ⟨hAL.mono (ball_subset_ball (hr₂.trans (min_le_left ..))),
        fun g hg => hPL g (ball_subset_ball (hr₂.trans (min_le_right ..)) hg)⟩
    · intro H g hg
      have hg' := hRealSub g hg
      have hShellLimit j := (hShell i w φ hφ hCompact hSupport J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hSupp hRead g hg' j).2
      exact hStops (hrd.trans (by dsimp [d]; simp)) uv S hRealGuard i w g hg φ hφ hCompact
        hZero J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hRead (hUV'' g hg') hShellLimit H
  constructor
  · apply packet8_shortLagTerminalTests_of_signedVolumeLimits D hr hr S
    intro i w φ hφ hCompact hSupport J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hSupp hRead
    obtain ⟨_, ⟨M, hM, hFinite⟩, hRealLimit⟩ :=
      hTests i w φ hφ hCompact hSupport J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hSupp hRead
    refine ⟨M, hM, _, hFinite, hRealLimit, ?_,
      hShell i w φ hφ hCompact hSupport J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hSupp hRead⟩
    intro g hg j
    exact hGuard i g (hSub c (by dsimp [d]; simp) hg) w w
      (J₁ ∘ (G i).chartInv) (J₂ ∘ (G i).chartInv) j
  · apply hReal (hrd.trans (by dsimp [d]; simp)) uv A S hWard hRealGuard
    intro i w g hg φ hφ hCompact hSupport J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hSupp hRead
    have hg' := hRealSub g hg
    obtain ⟨hUV', ⟨M, _, hFinite⟩, _⟩ :=
      hTests i w φ hφ hCompact hSupport J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hSupp hRead
    refine ⟨hUV' g hg', fun j => (hShell i w φ hφ hCompact hSupport J₁ J₂ hJ₁ hJ₂ hc₁ hc₂
      hSupp hRead g hg' j).2, M, fun H => (hFinite H).mono fun _ h => h.2 g ?_⟩
    exact ball_subset_ball (by linarith : r ≤ 2*r) hg'

end TiltedIsing.Impl.RG.Weak51
