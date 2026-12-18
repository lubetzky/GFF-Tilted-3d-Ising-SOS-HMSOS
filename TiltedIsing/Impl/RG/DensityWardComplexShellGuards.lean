-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexShellFromTerminals
public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.Reference.SelectedReceivingVacua
import TiltedIsing.Impl.RG.WardRetainedVacuumCompact
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.C3WardTerminalVacuumFactor
import TiltedIsing.Impl.Reference.C3WardRetainedVacuumLimit
import TiltedIsing.Impl.Reference.C3WardUVDiscGuard
import TiltedIsing.Impl.Reference.PositionTorusRunGuards
import TiltedIsing.Impl.Reference.ReceivingScalar

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- The UV and receiving vacuum guards on the finite prefix supply the
three ordinary and retained normalization guards for the tested shell.
The retained vacuum starts at the zero-stop vacuum on the same period. -/
theorem testedWardComplexShell_guards_of_vacua
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w₁ w₂ : ℤˣ)
    (J₁ J₂ : (ℝ × ℝ) → ℂ) (j : ℕ)
    (hRatio : ∀ k ≤ j, ‖nativeStepRatio D g k‖ < 1) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A L := packet7C3WardAbsorbedMarks D g L w₁ w₂
      (packet7C3WardPeriodizedFourier D L J₁) (packet7C3WardPeriodizedFourier D L J₂)
    (∀ᶠ L : ℝ in atTop,
      (∀ᶠ N : ℤ in atTop,
        scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
      scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
        (V 0 L) (0,0,0)).ordinary ≠ 0 ∧
      ∀ k ≤ j, nativeReceivingVacuum D g L k ≠ 0) →
    ∀ᶠ L : ℝ in atTop,
      ‖P.scalarRatio (limitLocalValues c (V j))‖ < 1 ∧
      scalarPart (V j L) = 0 ∧
      scalarPart (packet7C3WardAbsorbedWeight D g L j (A L j)).ordinary ≠ 0 ∧
      scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L j)
        (V j L) (A L j)).ordinary ≠ 0 := by
  intro P c V A hPeriod
  filter_upwards [hPeriod, eventually_gt_atTop (0 : ℝ)] with L hData hL
  obtain ⟨hUV, hInitial, hVac⟩ := hData
  let a₁ := packet7C3WardPeriodizedFourier D L J₁
  let a₂ := packet7C3WardPeriodizedFourier D L J₂
  have hShell (k : ℕ) (hk : k < j+1) :
      ‖P.scalarRatio (limitLocalValues c (V k))‖ < 1 ∧
      scalarPart (packet7C3WardAbsorbedWeight D g L k (A L k)).ordinary ≠ 0 := by
    refine ⟨hRatio k (Nat.le_of_lt_succ hk), ?_⟩
    change nativeReceivingVacuum D g L k ≠ 0
    exact hVac k (Nat.le_of_lt_succ hk)
  have hStart : scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
      (V 0 L) (A L 0)).ordinary ≠ 0 := by
    simpa only [packet7C3IntegrateMarks] using hInitial
  have hRet := packet7C3WardRetainedGuards_of_initialVacuum_and_shellGuards
    D g L hL w₁ w₂ a₁ a₂ (j+1) hUV hStart hShell
  exact ⟨(hShell j (Nat.lt_succ_self j)).1,
    scalarPart_nativePotential_eq_zero_of_vacua D g L j hUV
      (fun k hk => hVac k hk.le),
    (hShell j (Nat.lt_succ_self j)).2, hRet.2 j (Nat.le_succ j)⟩

/-- At fixed complex coupling, the scalar log estimates on a finite
receiving prefix supply the eventual guards for the tested shell.
The retained vacuum starts at the zero-stop vacuum on the same period. -/
theorem testedWardComplexShell_guards_of_vacuumLogs
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w₁ w₂ : ℤˣ)
    (J₁ J₂ : (ℝ × ℝ) → ℂ) (j : ℕ)
    (hRatio : ∀ k ≤ j, ‖nativeStepRatio D g k‖ < 1) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A L := packet7C3WardAbsorbedMarks D g L w₁ w₂
      (packet7C3WardPeriodizedFourier D L J₁) (packet7C3WardPeriodizedFourier D L J₂)
    (∀ᶠ L : ℝ in atTop,
      (∀ᶠ N : ℤ in atTop,
        scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
      scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
        (V 0 L) (0,0,0)).ordinary ≠ 0 ∧
      ∀ k ≤ j, Summable (fun n => ‖scalarPart (stepLogCoefficient
        (nativeReceivingCovariance D g L k)
        (substitute (gmt20NativeShellInput P c L (nativeStepRatio D g k) (V k L))) n)‖)) →
    ∀ᶠ L : ℝ in atTop,
      ‖P.scalarRatio (limitLocalValues c (V j))‖ < 1 ∧
      scalarPart (V j L) = 0 ∧
      scalarPart (packet7C3WardAbsorbedWeight D g L j (A L j)).ordinary ≠ 0 ∧
      scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L j)
        (V j L) (A L j)).ordinary ≠ 0 := by
  intro P c V A hPeriod
  apply testedWardComplexShell_guards_of_vacua D g w₁ w₂ J₁ J₂ j hRatio
  filter_upwards [hPeriod] with L hData
  obtain ⟨hUV, hInitial, hLog⟩ := hData
  have hVac (d : ℕ) (hd : d ≤ j+1) : ∀ k < d, nativeReceivingVacuum D g L k ≠ 0 := by
    induction d with
    | zero => simp
    | succ d ih =>
      exact nativeReceivingVacuum_ne_zero_succ_of_vacuumLog D g L d hUV
        (ih (Nat.le_of_succ_le hd)) (hLog d (Nat.le_of_succ_le_succ hd))
  exact ⟨hUV, hInitial, fun k hk => hVac (j+1) le_rfl k (Nat.lt_succ_of_le hk)⟩

/-- The complex terminal guard follows on a common fixed-chart disc from
the receiving ratio and vacuum bounds. Neither the stop nor the test
profiles enter the choice of disc. -/
theorem testedWardComplexShell_guards_on_disc_of_receivingVacua
    (D : AdaptedInfraredCutoffData)
    (hχ : ∀ q, D.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (Q : GMT20WardTorusParameters) {d : ℝ} (hd : 0 < d)
    (hRatio : ∀ g ∈ Metric.ball (0 : ℂ) d, ∀ j, ‖nativeStepRatio D g j‖ < 1)
    (hVac : ∀ g ∈ Metric.ball (0 : ℂ) d, ∀ j,
      ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D g L j ≠ 0) :
    ∃ r > 0, r ≤ d ∧
    ∀ (g : ℂ) (_ : g ∈ Metric.ball 0 r) (w₁ w₂ : ℤˣ)
      (J₁ J₂ : (ℝ × ℝ) → ℂ) (j : ℕ),
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A L := packet7C3WardAbsorbedMarks D g L w₁ w₂
      (packet7C3WardPeriodizedFourier D L J₁) (packet7C3WardPeriodizedFourier D L J₂)
    ∀ᶠ L : ℝ in atTop,
      ‖P.scalarRatio (limitLocalValues c (V j))‖ < 1 ∧
      scalarPart (V j L) = 0 ∧
      scalarPart (packet7C3WardAbsorbedWeight D g L j (A L j)).ordinary ≠ 0 ∧
      scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L j)
        (V j L) (A L j)).ordinary ≠ 0 := by
  obtain ⟨rUV, hrUV, LUV, NUV, hUV⟩ := packet7C3WardUVVacuum_ne_zero_on_disc D
  obtain ⟨rZero, hrZero, LZero, hZero⟩ := packet7C3WardRetainedZero_vacuum_ne_zero_on_disc D hχ Q
  let r := min d (min rUV rZero)
  refine ⟨r, lt_min hd (lt_min hrUV hrZero), min_le_left .., ?_⟩
  intro g hg w₁ w₂ J₁ J₂ j
  have hgd := Metric.ball_subset_ball (min_le_left d (min rUV rZero)) hg
  have hgUV := Metric.ball_subset_ball ((min_le_right d _).trans (min_le_left rUV rZero)) hg
  have hgZero := Metric.ball_subset_ball ((min_le_right d _).trans (min_le_right rUV rZero)) hg
  apply testedWardComplexShell_guards_of_vacua D g w₁ w₂ J₁ J₂ j (fun k _ => hRatio g hgd k)
  have hPrefix (n : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ k ≤ n, nativeReceivingVacuum D g L k ≠ 0 := by
    induction n with
    | zero => simpa using hVac g hgd 0
    | succ n ih =>
      filter_upwards [ih, hVac g hgd (n+1)] with L hL hNext k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hlt | rfl
      · exact hL k (Nat.le_of_lt_succ hlt)
      · exact hNext
  filter_upwards [eventually_ge_atTop LUV, eventually_ge_atTop LZero, hPrefix j]
    with L hLUV hLZero hL
  exact ⟨(eventually_ge_atTop NUV).mono (fun N hN => hUV L hLUV N hN g hgUV),
    (hZero L hLZero).2 g hgZero, hL⟩

/-- The receiving scale cap for the GMT17 input gives the complex tested shell
guards on a common disc across the selected compact chart family. -/
theorem testedWardComplexShell_guards_on_selectedDisc_of_proposition10
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hCap : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (i₀ : W.weights × DressedSourceParameter s.val b) :
    ∃ r > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ (g : ℂ) (_ : g ∈ Metric.ball 0 r) (w₁ w₂ : ℤˣ)
        (J₁ J₂ : (ℝ × ℝ) → ℂ) (j : ℕ),
      let A := packet7C3Parameters D
      let c := packet7InitialRadius D
      let V := gmt20NativePotential A packet7C3UVProfile c packet7Gaussian g
      let marked L := packet7C3WardAbsorbedMarks D g L w₁ w₂
        (packet7C3WardPeriodizedFourier D L J₁) (packet7C3WardPeriodizedFourier D L J₂)
      ∀ᶠ L : ℝ in atTop,
        ‖A.scalarRatio (limitLocalValues c (V j))‖ < 1 ∧
        scalarPart (V j L) = 0 ∧
        scalarPart (packet7C3WardAbsorbedWeight D g L j (marked L j)).ordinary ≠ 0 ∧
        scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L j)
          (V j L) (marked L j)).ordinary ≠ 0 := by
  let D₀ := packet7C3SelectedChart P i₀
  let lo := s.val / (4 * (1+b*s.val))
  have hlo : 0 < lo := (packet7C3SelectedChart_gaussianWidth_mem_compact P i₀).1
  have hSqrt : Real.sqrt 1000 ≤ 64 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hSmall : Real.sqrt 1000 * (1/4096 : ℝ) ≤ 1/64 := by
    calc
      _ ≤ 64 * (1/4096 : ℝ) := mul_le_mul_of_nonneg_right hSqrt (by norm_num)
      _ = _ := by norm_num
  obtain ⟨rVac, hrVac, hUV⟩ := packet8WardRetainedZero_vacuum_ne_zero_on_compact
    D₀ (packet7C3SelectedChart_profile P i₀) ((packet7C3Parameters D₀).toWard 0)
    (hi := 1/2) hlo (pow_pos s.property 2) (1/4096) (by norm_num) hSmall
  obtain ⟨d, hd, hReceiving⟩ :=
    (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose_spec.2 P hCap
  refine ⟨min d rVac, lt_min hd hrVac, ?_⟩
  intro i D g hg w₁ w₂ J₁ J₂ j
  have hgd := Metric.ball_subset_ball (min_le_left d rVac) hg
  have hgVac := Metric.ball_subset_ball (min_le_right d rVac) hg
  apply testedWardComplexShell_guards_of_vacua D g w₁ w₂ J₁ J₂ j
    (fun k _ => ((hReceiving i).1 g hgd k).trans_lt (by norm_num))
  have hPrefix : ∀ᶠ L : ℝ in atTop, ∀ k ∈ Finset.range (j+1), nativeReceivingVacuum D g L k ≠ 0 :=
    (eventually_all_finset _).mpr fun k _ => ((hReceiving i).2 k).mono fun _ h => h g hgd
  filter_upwards [eventually_ge_atTop (max 1 lo⁻¹), hPrefix] with L hL hV
  obtain ⟨hCutoff, -, hZero⟩ := hUV D (packet7C3SelectedChart_profile P i)
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    (packet7W4_selectedChart_discriminant_ge P i) L hL
  exact ⟨hCutoff.mono (fun _ h => h g hgVac), hZero g hgVac,
    fun k hk => hV k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩

end TiltedIsing.Impl.Reference.Packet7R1
