-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedShortLagCap
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioShortLagRobust
import TiltedIsing.Impl.RG.FiniteWindowStagedCarryGuardOnShortLag
import TiltedIsing.Impl.RG.FiniteWindowStagedInitialOnSelected
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherEstimates
import TiltedIsing.Impl.RG.FiniteWindowStagedRootEstimates
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import Mathlib.Tactic

public section

open Filter TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Height
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun.PlaneContract Packet7R1

private theorem stagedBinders_of_selectedGuards
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b)
    {R₀ : ℝ≥0} (hR₀ : 0 < R₀)
    (hBall : ∀ i : Ws.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
        Packet9UVPhysicalRescaledBallAt D L (Fin.elim0 : Fin 0 → ℤˣ)
          (Fin.elim0 : Fin 0 → ℤ × ℤ) R₀)
    (hGuardsEx : ∃ dG > (0 : ℝ), Packet9StagedSelectedGuards P dG) :
    ∃ H > (0 : ℝ), ∀ (C : ℝ), 0 ≤ C → ∀ dCap > (0 : ℝ),
    (∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ), |u| < dCap →
      ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet9StagedOrdinaryCap (packet7C3SelectedChart P i) u J H 0 (C * |u|)) →
    ∃ d > (0 : ℝ), ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ), |u| < d →
    ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
      let D := packet7C3SelectedChart P i
      Packet9JointStopGuards D u J ∧ Packet9JointStopVacua D u J ∧
      Packet9JointStopTerminalVacuum D u J ∧ Packet9StagedJetEstimates (7 / 10) D u J := by
  let a := 20 * Real.sqrt stagedWordConst
  let b₁ := 16 * Real.sqrt (max 1 (384 / Real.pi^2))
  let b₂ := 16 * Real.sqrt (max 1 (169 / (4 * Real.pi)))
  let H := max 1 (max a (max b₁ b₂))
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left ..)
  have ha : a ≤ H := (le_max_left a _).trans (le_max_right 1 _)
  have hb : max b₁ b₂ ≤ H := (le_max_right a _).trans (le_max_right 1 _)
  obtain ⟨tA, htA, hAssembly⟩ :=
    packet9StagedJetEstimates_of_checklist P (packet9StagedClusterBound_holds P)
  obtain ⟨tH, htH, c, hc, hHigher⟩ := packet9StagedHigherStepEstimates_of_ordinaryCap P
  obtain ⟨tR, htR, r, hr, hRoot⟩ := packet9StagedRootEstimates_of_ordinaryCap P
  obtain ⟨tV, htV, dV, hdV, hVac⟩ :=
    packet9JointStopVacua_on_selected_of_physicalBall_and_ordinaryCap P hR₀ hBall
  obtain ⟨dT, hdT, hTerm⟩ := packet9JointStopTerminalVacuum_on_selected_of_guards_and_vacua P
  obtain ⟨dI, hdI, hInit⟩ :=
    packet9StagedInitialJetEstimates_on_selected_of_physicalBall P H hH hR₀ hBall
  obtain ⟨dG, hdG, hGuards⟩ := hGuardsEx
  let t := min (min tA tH) (min tR tV)
  have ht : 0 < t := lt_min (lt_min htA htH) (lt_min htR htV)
  refine ⟨H, hH, fun C hC dCap hdCap hCap => ?_⟩
  let d := min (min dG dI) (min (min dV dT) (min dCap (t / (C+1))))
  have hd : 0 < d := lt_min (lt_min hdG hdI)
    (lt_min (lt_min hdV hdT) (lt_min hdCap (div_pos ht (by positivity))))
  refine ⟨d, hd, fun i u hu m J => ?_⟩
  let D := packet7C3SelectedChart P i
  have hWidth : packet7InitialRadius D / 2 ≤ 1 :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2.trans (by norm_num)
  have huGI := hu.trans_le (min_le_left (min dG dI) _)
  have huVT := hu.trans_le ((min_le_right (min dG dI) _).trans (min_le_left (min dV dT) _))
  have huCap := hu.trans_le ((min_le_right (min dG dI) _).trans (min_le_right (min dV dT) _))
  have hMass : C * |u| ≤ t := calc
    C * |u| ≤ (C+1) * |u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ t := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < C+1)).mp
        (huCap.le.trans (min_le_right dCap _))
  have hCapAt : Packet9StagedOrdinaryCap D u J H 0 t := by
    have h := hCap i u (huCap.trans_le (min_le_left _ _)) J
    filter_upwards [h] with L hL₀ hL
    filter_upwards [hL₀ hL] with M hM
    dsimp only
    intro j hj
    exact (hM j hj).trans (ENNReal.ofReal_le_ofReal hMass)
  have hTk := min_le_left (min tA tH) (min tR tV)
  have hTv := min_le_right (min tA tH) (min tR tV)
  have hG := hGuards i u (huGI.trans_le (min_le_left _ _))
  have hReg := packet9JointStopGuards_of_stagedStepGuards D u J hG
  have hV := hVac i u J H 0 t (huVT.trans_le (min_le_left _ _)) ha le_rfl
    (hTv.trans (min_le_right _ _)) hG hCapAt
  have hT := hTerm i u (huVT.trans_le (min_le_right _ _)) J hReg hV
  have hHig := hHigher i u J H 0 t hWidth ha le_rfl ht.le (hTk.trans (min_le_right _ _))
    hG hReg hV hT hCapAt
  have hR := hRoot i u J H 0 t hWidth ha ((le_max_left b₁ b₂).trans hb)
    ((le_max_right b₁ b₂).trans hb) le_rfl ht.le (hTv.trans (min_le_left _ _)) hG hReg hV hT hCapAt
  obtain ⟨B, hI⟩ := hInit i u (huGI.trans_le (min_le_right _ _)) J
  exact ⟨hReg, hV, hT, hAssembly i u J H 0 t c r B hWidth ha le_rfl ht.le
    (hTk.trans (min_le_left _ _)) hc hr hG hReg hV hT hCapAt hHig hR hI _ (by norm_num)⟩


/-- The canonical ShortLag member supplies all four staged telescope binders at ratio bound
7/10 by the selected carry guard and the ordinary cap. -/
theorem packet9StagedTelescopeBinders_on_shortLag
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) :
    let P := (packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
        ((64 * (1 + Real.sqrt 1000))⁻¹) (by positivity)
        (by rw [mul_inv_le_iff₀ (by positivity)]; nlinarith only [Real.sqrt_nonneg 1000])).choose.hRun.selection.P
    ∃ d > (0 : ℝ), ∀ i (u : ℝ), |u| < d →
      ∀ (m : ℕ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet9JointStopGuards (packet7C3SelectedChart P i) u J ∧
        Packet9JointStopVacua (packet7C3SelectedChart P i) u J ∧
        Packet9JointStopTerminalVacuum (packet7C3SelectedChart P i) u J ∧
        Packet9StagedJetEstimates (7 / 10 : ℝ) (packet7C3SelectedChart P i) u J := by
  intro P
  let I := (packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
        ((64 * (1 + Real.sqrt 1000))⁻¹) (by positivity)
        (by rw [mul_inv_le_iff₀ (by positivity)]; nlinarith only [Real.sqrt_nonneg 1000])).choose
  by_cases hne : Nonempty (I.weights.weights ×
      DressedSourceParameter I.hRun.selection.s.val I.hRun.selection.b)
  · obtain ⟨i₀⟩ := hne
    let D₀ := packet7C3SelectedChart P i₀
    obtain ⟨σ, hσ, hBall⟩ := packet9UVPhysicalBall_on_vacuumPacket P
    obtain ⟨dCarry, hdCarry, hCarry⟩ :=
      packet9StagedCarryGuard_on_shortLag hBulk hL hksw hPrinted F hF D₀
    have hGuardsEx := packet9StagedSelectedGuards_of_carry P hdCarry hCarry
    have hBall0 : ∀ i,
        let D := packet7C3SelectedChart P i
        ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
          Packet9UVPhysicalRescaledBallAt D L (Fin.elim0 : Fin 0 → ℤˣ)
            (Fin.elim0 : Fin 0 → ℤ × ℤ) σ := by
      intro i D L hPos hSide
      exact hBall i hPos hSide Fin.elim0 Fin.elim0
    have hMain := stagedBinders_of_selectedGuards P hσ hBall0 hGuardsEx
    obtain ⟨H, hH, hStaged⟩ := hMain
    have hCapEx := packet9StagedOrdinaryCap_on_shortLag hBulk hL hksw hPrinted F hF D₀ H hH.le
    obtain ⟨dCap, C, hdCap, hC, hCap⟩ := hCapEx
    obtain ⟨d, hd, hFinal⟩ := hStaged C hC dCap hdCap (by intro i u hu m J; exact hCap i u hu J)
    exact ⟨d, hd, fun i u hu m J => hFinal i u hu J⟩
  · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩


end TiltedIsing.Impl.RG.Weak51.FiniteWindow
