-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalFrame
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledPhysicalForcing
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledLocalizedReserve
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledPhysicalForcing
import TiltedIsing.Impl.Transfer.LastModeMovingF54DegreeReserve
import TiltedIsing.Impl.Transfer.LastModeMovingF54ShellReserve
import Mathlib.Tactic

/-! # Localized insertion forcing on a prescribed sampled frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The spatial and degree reserves for the localized marked contraction.
The parameters `b` and `c` come from the uniform chart estimate. They
are fixed before the frame, first step, or insertion (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] def WitnessSampledLocalizedReserve (b c : ℝ) (P : JetFlowConstants) : Prop :=
  P.κ / 2 ≤ c ∧
    (1 + 64 * b * (128 / (P.κ / 2) ^ 2)) *
      (4 * jetKernelOneStepSelfConstant * (Real.sqrt P.cΓ / P.ρ) ^ 2) ≤ 1 / 16

/-- For fixed shell costs, choose the flow calculus and its localized
degree reserve before the outer scale is selected. At a frame using this
calculus, the forcing estimate uses its actual shell budget and ratios.
The support, twist, and normalized input chart are all quantified after
the constants (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessSampledFramedForcing_of_localizedReserve :
    ∃ (b c cap : ℝ), 0 < b ∧ 0 < c ∧ 0 < cap ∧
      (∀ κ : {x : ℝ // 0 < x}, κ.val ≤ cap →
        ∀ c₁ cΓ : ℝ, 0 < c₁ → 0 < cΓ →
        ∃ P : JetFlowConstants, P.κ = κ.val ∧ P.c₁ = c₁ ∧ P.cΓ = cΓ ∧
          @JetFlowCalculusBounds lastMode_commonF54SamplingKernel P ∧
          WitnessSampledLocalizedReserve b c P) ∧
      ∀ (P : JetFlowConstants), WitnessSampledLocalizedReserve b c P →
        ∀ sMin : ℝ, 0 < sMin →
        ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 32 ∧ 0 < C ∧
          WitnessSampledPhysicalForcingOnShellsAt P sMin r C := by
  obtain ⟨b, c, hb, hc, forcing⟩ := witnessEndpoint_sampledPhysicalForcing_of_shellBudget
  obtain ⟨cap, hcap, choose⟩ := @witnessEndpoint_sampledCalculusConstants_with_localizedReserve
    lastMode_commonF54SamplingKernel b hb
  refine ⟨b, c, min cap (2 * c), hb, hc, lt_min hcap (mul_pos (by norm_num) hc), ?_, ?_⟩
  · intro κ hκ c₁ cΓ hc₁ hcΓ
    obtain ⟨P, heq, hLine, hGram, hCalc, hDegree⟩ :=
      choose κ (hκ.trans (min_le_left _ _)) c₁ cΓ hc₁ hcΓ
    refine ⟨P, heq, hLine, hGram, hCalc, ⟨?_, hDegree⟩⟩
    rw [heq]
    exact (div_le_iff₀ (by norm_num)).mpr (mul_comm c 2 ▸ hκ.trans (min_le_right _ _))
  · intro P hP sMin hsMin
    exact forcing P hP.1 hP.2 sMin hsMin

/-- Choose the marked and vacuum degrees for the physical frame before
the common outer scale is fixed. The new frame uses the same stopping
interval, inverse estimate, and spatial shell costs. Its shell budget
holds for the same physical charts and histories at a common positive
ratio cap. The additional degree can be paid when choosing the first
step (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessSampledFrameCalculus_with_localizedForcing :
    ∃ b c cap : ℝ, 0 < b ∧ 0 < c ∧ 0 < cap ∧
      (∀ (P : JetFlowConstants), WitnessSampledLocalizedReserve b c P →
        ∀ sMin : ℝ, 0 < sMin →
          ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 32 ∧ 0 < C ∧
            WitnessSampledPhysicalForcingOnShellsAt P sMin r C) ∧
    ∀ {H : ℝ} (B : LastModeSampledFrameCalculus H), B.flow.κ ≤ cap →
      ∃ B' : LastModeSampledFrameCalculus H,
        B'.lo = B.lo ∧ B'.flow.κ = B.flow.κ ∧
        B'.flow.c₁ = B.flow.c₁ ∧ B'.flow.cΓ = B.flow.cΓ ∧
        WitnessSampledLocalizedReserve b c B'.flow ∧
        ∀ {W : Set NormalizedLiquidWeight} (F : W → DressedDispersionSourceExactZeroFamily)
          (s : {x : ℝ // 0 < x}), B.Supports F s → B'.Supports F s := by
  obtain ⟨b, c, cap, hb, hc, hcap, chooseFlow, forcing⟩ :=
    witnessSampledFramedForcing_of_localizedReserve
  obtain ⟨vacCap, hVacCap, chooseVac⟩ :=
    @jetFlow_choose_calculus_constants lastMode_commonF54SamplingKernel
  refine ⟨b, c, min cap vacCap, hb, hc, lt_min hcap hVacCap, forcing, ?_⟩
  intro H B hκ
  obtain ⟨P, hPκ, hP₁, hPΓ, hCalc, hReserve⟩ := chooseFlow ⟨B.flow.κ, B.flow.κ_pos⟩
    (hκ.trans (min_le_left _ _)) B.flow.c₁ B.flow.cΓ B.flow.c₁_pos B.flow.cΓ_pos
  let G := max B.vacuum.cΓ (((5 / 4 : ℝ) * P.ρ) ^ 2)
  have hG : 0 < G := B.vacuum.cΓ_pos.trans_le (le_max_left _ _)
  obtain ⟨V, hVκ, hV₁, hVΓ, hVac⟩ := chooseVac ⟨B.flow.κ, B.flow.κ_pos⟩
    (hκ.trans (min_le_right _ _)) B.vacuum.c₁ G B.vacuum.c₁_pos hG
  have hρ : (5 / 4 : ℝ) * P.ρ ≤ V.ρ := by
    have hVpos := zero_lt_one.trans_le V.rho_ge_one
    have hGram : 4 * Real.sqrt G ≤ 0.09 * V.ρ := by
      rw [← hVΓ]
      exact (div_le_iff₀ hVpos).mp (by simpa only [mul_div_assoc] using V.gram_reserve)
    have hsq : (5 / 4 : ℝ) * P.ρ ≤ Real.sqrt G := by
      rw [← Real.sqrt_sq (show 0 ≤ (5 / 4 : ℝ) * P.ρ by positivity [P.rho_ge_one])]
      exact Real.sqrt_le_sqrt (le_max_right _ _)
    exact hsq.trans (by linarith only [hGram, hVpos])
  let η := min B.ratioCap (min P.ε₀ V.ε₀)
  let B' : LastModeSampledFrameCalculus H :=
    { B with
      flow := P
      vacuum := V
      ratioCap := η
      ratioCap_pos := lt_min B.ratioCap_pos (lt_min P.epsilon_pos V.epsilon_pos)
      flowCalculus := hCalc
      vacuumCalculus := hVac
      spatial_eq := hVκ.trans hPκ.symm
      degree_le := hρ
      gram_eq := by rw [hPΓ, hP₁]; exact B.gram_eq }
  refine ⟨B', rfl, hPκ, hP₁, hPΓ, hReserve, ?_⟩
  intro W F s hB w M hs hχ
  obtain ⟨hForward, hShells⟩ := hB w M hs hχ
  refine ⟨hForward, ?_⟩
  intro hRatio
  obtain ⟨hInv, hBudget, hPlanar, hVacShell⟩ :=
    hShells (fun j => (hRatio j).trans (min_le_left _ _))
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
  let ζ (j : ℕ) := 1 + (R.z (j + 1) : ℂ)
  have hζ (j : ℕ) : ‖ζ j - 1‖ ≤ η := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hRatio j
  refine ⟨hInv, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [B', hPκ, hP₁, hPΓ] using hBudget.1
  · intro j
    have hj : ‖ζ j - 1‖ ≤ P.ε₀ :=
      (hζ j).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨hj, lastMode_sampledShell_degreeReserve_of_f54 P le_rfl (ζ j)
      (hj.trans (@JetFlowCalculusBounds.radius_le lastMode_commonF54SamplingKernel P hCalc))⟩
  · simpa only [B', hPκ, hP₁, hPΓ] using hBudget.2.2
  · simpa only [B', hPκ, hP₁] using hPlanar
  · intro j
    refine ⟨(hζ j).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
    change SourceRGShellBounds M.chart j V.κ V.c₁ V.cΓ _
    rw [hVκ, hV₁]
    have hGram : B.vacuum.cΓ ≤ V.cΓ := hVΓ.symm ▸ le_max_left _ _
    apply lastMode_sourceShellBounds_raiseGram hGram
    simpa only [B.spatial_eq] using (hVacShell j).2

/-- Transport the shell budget of the prescribed frame to the causal
output whose history is realized by its physical member. This keeps the
same normalized shells and the same stopping interval through the
marked readout (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessSampledFramedForcing_shellBudget
    {F : RG.DressedDispersionSourceExactZeroFamily}
    (M : LastModeSampledNormalizationMember F) {H : ℝ}
    (B : LastModeSampledFrameCalculus H)
    (hShells : LastModeSampledFrameShellsAt M H B.lo B.inverseBound B.planarGram B.ratioCap
      B.flow B.vacuum)
    {κ ρ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput M.chart κ ρ)
    (hO : O.FlowIsCausal) (hHistory : O.flow.history = M.history)
    (hRatios : ∀ j, |O.referenceNormalization (j + 1) / O.referenceNormalization j - 1| ≤ B.ratioCap) :
    LastModeSampledF54ShellBudget M.chart O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
      H B.lo B.flow := by
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
  obtain ⟨_, _, _, _, _, hH, _, hZ, hg, _, _⟩ := hO
  rw [← hH, hHistory] at hZ hg
  change O.referenceNormalization = R.Z at hZ
  have hRatio (j : ℕ) : O.referenceNormalization (j + 1) / O.referenceNormalization j =
      1 + R.z (j + 1) := by
    have hpos : R.Z j ≠ 0 := by rw [← hZ]; exact (O.referenceNormalization_pos j).ne'
    rw [hZ, (R.step j).2, mul_comm, mul_div_cancel_right₀ _ hpos]
  have hRatios' (j : ℕ) : |R.z (j + 1)| ≤ B.ratioCap := by
    simpa only [hRatio j, add_sub_cancel_left] using hRatios j
  obtain ⟨_, hBudget, _, _⟩ := hShells hRatios'
  have hComplex : (fun j => (O.referenceNormalization (j + 1) : ℂ) /
      (O.referenceNormalization j : ℂ)) = fun j => 1 + (R.z (j + 1) : ℂ) := by
    funext j
    rw [← Complex.ofReal_div, hRatio j, Complex.ofReal_add, Complex.ofReal_one]
  rw [hg, hComplex]
  exact hBudget

end TiltedIsing.Impl.Transfer
