-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardTerminalHolomorphy
public import TiltedIsing.Impl.RG.DensityWardComplexShellGuards
import TiltedIsing.Impl.RG.WardRetainedVacuumCompact
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.C3WardTerminalVacuumFactor

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- On the GMT17 Proposition 10 receiving scale, one eventual period bound gives the
terminal holomorphy on the whole selected disc at each fixed stop. The
scalar coordinate holomorphy of the incoming reads is the open input. -/
theorem selectedTestedWardTerminal_eventually_analyticOnNhd_of_reads
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hCap : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (i₀ : W.weights × DressedSourceParameter s.val b) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
    let D := packet7C3SelectedChart P i
    let G := packet7C3Parameters D
    let c := packet7InitialRadius D
    ∀ (w₁ w₂ : ℤˣ) (J₁ J₂ : (ℝ × ℝ) → ℂ) {r : ℝ}, r ≤ d →
    let a₁ L := packet7C3WardPeriodizedFourier D L J₁
    let a₂ L := packet7C3WardPeriodizedFourier D L J₂
    let V g L j := gmt20NativePotential G packet7C3UVProfile c packet7Gaussian g j L
    let A g L j := packet7C3WardAbsorbedMarks D g L w₁ w₂ (a₁ L) (a₂ L) j
    (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r, ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticAt ℂ (fun z => read (V z L j)) g ∧
      AnalyticAt ℂ (fun z => read (A z L j).1) g ∧
      AnalyticAt ℂ (fun z => read (A z L j).2.1) g ∧
      AnalyticAt ℂ (fun z => read (A z L j).2.2) g) →
    ∀ j, ∀ᶠ L : ℝ in atTop, AnalyticOnNhd ℂ
      (fun g => packet7C3WardTestedTerminalScalar D g L w₁ w₂ (a₁ L) (a₂ L) j) (ball 0 r) := by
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
  intro i D G c w₁ w₂ J₁ J₂ r hr a₁ a₂ V A hRead j
  have hDiscD : ball (0 : ℂ) r ⊆ ball 0 d := ball_subset_ball (hr.trans (min_le_left ..))
  have hDiscVac : ball (0 : ℂ) r ⊆ ball 0 rVac := ball_subset_ball (hr.trans (min_le_right ..))
  have hPrefix : ∀ᶠ L : ℝ in atTop, ∀ k ∈ Finset.range (j+1), ∀ g ∈ ball (0 : ℂ) d,
      nativeReceivingVacuum D g L k ≠ 0 :=
    (eventually_all_finset _).mpr fun k _ => (hReceiving i).2 k
  filter_upwards [eventually_ge_atTop (max 1 lo⁻¹), hPrefix, hRead j] with L hL hV hReads
  intro g hg
  obtain ⟨hCutoff, _, hZero⟩ := hUV D (packet7C3SelectedChart_profile P i)
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    (packet7W4_selectedChart_discriminant_ge P i) L hL
  have hLpos : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hInitial : scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
      (V g L 0) (A g L 0)).ordinary ≠ 0 := by
    simpa only [packet7C3IntegrateMarks, V, gmt20NativePotential] using hZero g (hDiscVac hg)
  have hShell (k : ℕ) (hk : k < j+1) :
      ‖G.scalarRatio (limitLocalValues c (fun L' => V g L' k))‖ < 1 ∧
      scalarPart (packet7C3WardAbsorbedWeight D g L k (A g L k)).ordinary ≠ 0 :=
    ⟨((hReceiving i).1 g (hDiscD hg) k).trans_lt (by norm_num),
      hV k (Finset.mem_range.mpr hk) g (hDiscD hg)⟩
  have hRetained := packet7C3WardRetainedGuards_of_initialVacuum_and_shellGuards
    D g L hLpos w₁ w₂ (a₁ L) (a₂ L) (j+1) (hCutoff.mono (fun _ h => h g (hDiscVac hg)))
    hInitial hShell
  exact packet7C3WardTestedTerminalScalar_analyticAt_of_reads D L w₁ w₂ (a₁ L) (a₂ L) j
    (hReads g hg) (hRetained.2 j (Nat.le_succ j))

end TiltedIsing.Impl.Reference.Packet7R1
