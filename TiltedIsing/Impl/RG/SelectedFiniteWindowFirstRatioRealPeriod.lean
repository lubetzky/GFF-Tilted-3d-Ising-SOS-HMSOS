-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstNativeRatioLimit

/-! # The first absorbed ratio in the real-period convention -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1

/-- At depth one the physical cutoff passage and the subsequent period
passage use one cutoff-free ratio on the real-period tail. -/
theorem selectedFiniteWindow_zAt_one_cutoff_then_realPeriod
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∃ Z : ℝ → ℂ,
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun M : ℕ => zAt ⟨D,L,hL,M⟩ g 1) atTop (𝓝 (Z L))) ∧
        Tendsto Z atTop (𝓝 (nativeStepRatio D (g : ℂ) 1)) := by
  classical
  obtain ⟨d,hd,H⟩ := selectedFiniteWindow_zAt_one_physicalLimits_eq_native P
  refine ⟨d,hd,?_⟩
  intro i g hg D
  let b₀ := max 1 (packet7InitialRadius D/2)⁻¹
  let S := {L : ℝ // b₀ ≤ L}
  let J : ℝ → S := fun L => ⟨max b₀ L,le_max_left ..⟩
  have hJ : Tendsto J atTop atTop := tendsto_atTop.2 fun B =>
    (eventually_ge_atTop B.val).mono fun L hL => hL.trans (le_max_right ..)
  obtain ⟨Z,hCut,hVol⟩ := H i g hg
  let Zreal (L : ℝ) := if h : b₀ ≤ L then Z ⟨L,h⟩ else 0
  refine ⟨Zreal,?_,?_⟩
  · filter_upwards [hJ.eventually hCut,eventually_ge_atTop b₀] with L hL hLarge
    intro hpos
    simpa only [J,max_eq_right hLarge,Zreal,dif_pos hLarge] using hL
  · refine (hVol.comp hJ).congr' ?_
    filter_upwards [eventually_ge_atTop b₀] with L hL
    simp [Function.comp_def,J,Zreal,hL,max_eq_right hL]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
