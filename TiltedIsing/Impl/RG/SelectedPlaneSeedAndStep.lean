-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
public import TiltedIsing.Impl.Reference.SelectedUVStart
public import TiltedIsing.Impl.Reference.PositionShellTrim
public import TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import Mathlib.Tactic

@[expose] public section

open Filter
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Extend the positive-row trim selector through source degree two. At
source degree two every positive even field row is already above the
relevance threshold, so the trim keeps the row unchanged. -/
noncomputable def nativePositionTrimOfPositiveAtMostTwo
    {f m : ℕ} (dirs : Fin f → List (Fin 2)) (hf : Even f) (hpos : 0 < f)
    (hm : m ≤ 2) : NativePositionTrim f m dirs := by
  classical
  by_cases hm1 : m ≤ 1
  · exact nativePositionTrimOfPositive dirs hf hpos hm1
  · have hm2 : m = 2 := by omega
    subst m
    have hhalf : 1 ≤ f / 2 := by
      obtain ⟨k, hk⟩ := hf
      have hkpos : 0 < k := by omega
      rw [hk]
      omega
    have hdim : 3 ≤ f / 2 + (ordinaryJetOrder dirs + 2) := by omega
    exact .keep hdim

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- At a selected chart, one common coupling disc gives the quarter-step bound needed by the
plane history density and the eventual nonvanishing of the restored zero-source UV vacuum. The
rate follows from the selected kinetic estimate after shrinking its original coupling radius. -/
theorem selectedPlaneUVVacuumAndRatioGuard
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℝ,
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < ε →
        let D := packet7C3SelectedChart P i
        ‖nativeStepRatio D g 0‖ ≤ 1 / 4 ∧
          ∀ L ≥ L₀, ∀ᶠ N : ℤ in atTop,
            scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
              (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0 := by
  obtain ⟨d, C, hd, hC, hkin⟩ := selectedNativeUV_kinetic_le P
  obtain ⟨(dVac : ℝ), hVacPos, L₀, hvac⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  let ε := min d (min dVac (1 / (4 * C)))
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hεd : ε ≤ d := by
    dsimp [ε]
    exact min_le_left _ _
  have hεv : ε ≤ dVac := by
    dsimp [ε]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hεC : ε ≤ 1 / (4 * C) := by
    dsimp [ε]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, L₀, ?_⟩
  intro i g hg D
  have hgD : ‖g‖ < d := hg.trans_le hεd
  have hgv : ‖g‖ < dVac := hg.trans_le hεv
  have hgC : ‖g‖ < 1 / (4 * C) := hg.trans_le hεC
  have hlinear := (hkin i g hgD).1
  have hratioStrict : ‖nativeStepRatio D g 0‖ < 1 / 4 := by
    calc
      ‖nativeStepRatio D g 0‖ ≤ C * ‖g‖ := hlinear
      _ < C * (1 / (4 * C)) := mul_lt_mul_of_pos_left hgC hC
      _ = 1 / 4 := by field_simp [hC.ne']
  have hratio : ‖nativeStepRatio D g 0‖ ≤ 1 / 4 := hratioStrict.le
  refine ⟨hratio, ?_⟩
  intro L hL
  exact hvac i g hgv.le L hL

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
