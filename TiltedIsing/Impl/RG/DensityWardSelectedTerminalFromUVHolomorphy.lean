-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardUniformTerminalHolomorphy
public import TiltedIsing.Impl.RG.DensityWardAbsorbedHolomorphy
public import TiltedIsing.Impl.Reference.SelectedReceivingVacua

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The selected terminal is holomorphic at every fixed stop once the
ordinary and marked UV reads and the plane shell ratios are holomorphic.
The shell vacuum guards come from the GMT17 input on the selected chart. -/
theorem selectedTestedWardTerminal_eventually_analyticOnNhd_of_UV_and_ratios
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hCap : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (i₀ : W.weights × DressedSourceParameter s.val b) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    ∀ (w₁ w₂ : ℤˣ) (J₁ J₂ : (ℝ × ℝ) → ℂ) {r : ℝ}, r ≤ d →
    let a₁ L := packet7C3WardPeriodizedFourier D L J₁
    let a₂ L := packet7C3WardPeriodizedFourier D L J₂
    let V g L := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g 0 L
    let A g L := packet7C3WardAbsorbedMarks D g L w₁ w₂ (a₁ L) (a₂ L) 0
    (∀ j, AnalyticOnNhd ℂ (fun g => nativeStepRatio D g j) (ball 0 r)) →
    (∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r, ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticAt ℂ (fun z => read (V z L)) g ∧ AnalyticAt ℂ (fun z => read (A z L).1) g ∧
      AnalyticAt ℂ (fun z => read (A z L).2.1) g ∧ AnalyticAt ℂ (fun z => read (A z L).2.2) g) →
    ∀ j, ∀ᶠ L : ℝ in atTop, AnalyticOnNhd ℂ
      (fun g => packet7C3WardTestedTerminalScalar D g L w₁ w₂ (a₁ L) (a₂ L) j) (ball 0 r) := by
  obtain ⟨d₁, hd₁, hTerminal⟩ :=
    selectedTestedWardTerminal_eventually_analyticOnNhd_of_reads P hsupport hPrinted hCap i₀
  obtain ⟨d₂, hd₂, hVac⟩ :=
    (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose_spec.2 P hCap
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro i D c w₁ w₂ J₁ J₂ r hr a₁ a₂ V A hRatio hUV
  have hDisc : ball (0 : ℂ) r ⊆ ball 0 d₂ := ball_subset_ball (hr.trans (min_le_right ..))
  apply hTerminal i w₁ w₂ J₁ J₂ (hr.trans (min_le_left ..))
  intro j
  have hPrefix : ∀ᶠ L : ℝ in atTop, ∀ k ∈ Finset.range j, ∀ g ∈ ball (0 : ℂ) d₂,
      nativeReceivingVacuum D g L k ≠ 0 :=
    (eventually_all_finset _).mpr fun k _ => (hVac i).2 k
  filter_upwards [hUV, hPrefix] with L hUVL hVL
  intro g hg
  exact wardAbsorbedMarks_reads_analyticAt_of_UV_and_ratios D L w₁ w₂ (a₁ L) (a₂ L) j
    (hUVL g hg) (fun k hk => ⟨hRatio k g hg, ((hVac i).1 g (hDisc hg) k).trans (by norm_num),
      hVL k (Finset.mem_range.mpr hk) g (hDisc hg)⟩)

end TiltedIsing.Impl.Reference.Packet7R1
