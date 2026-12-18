-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedWordMain
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPhysicalSeed
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrence
import Mathlib.Tactic

/-! # The guards of the staged jet estimates on the selected charts 

The step bounds of `FiniteWindowStagedWordMain` take, for the step `j`, the guards
`‖z_j‖ ≤ 1/2` and `j + 1 < jointStop → ‖z_{j+1}‖ ≤ 1/201`. This file collects them on the
 selected charts `packet7C3SelectedChart P i` and on the coupling disc `|g| < d`, which
is where the `SharedRecurrence` supplies them (`SharedRecurrence`).

* `packet9StagedSeedGuard` (PROVEN): `‖z_0‖ ≤ 1/2` eventually on a disc, from
 `selectedFiniteWindow_ordinarySeedMass_read_on_disc` (the seed);
* `Packet9StagedCarryGuard`: the carry `‖z_{j+1}‖ ≤ 1/201` for every `j < jointStop`, eventually,
 the second conjunct of the conclusion of the 
 `finiteWindow_preStop_kineticSuccessors_of_p267SharedRecurrence`;
* `packet9StagedSelectedGuards_of_p267SharedRecurrence` (PROVEN from `SharedRecurrence P`):
 the carry guard is the second conjunct of that projection;
* `packet9StagedSelectedGuards_of_carry` (PROVEN): both guards of every step `j < jointStop`. -/

@[expose] public section

open Filter TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The two guards of the prepared steps `j < jointStop` of the window `w` at the coupling `g`:
`‖z_j‖ ≤ 1/2` and, below the joint stop, `‖z_{j+1}‖ ≤ 1/201`. -/
def StagedStepGuards (w : Window) (g : ℝ) : Prop :=
  ∀ j < jointStop w, ‖zAt w g j‖ ≤ 1 / 2 ∧ (j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201)

/-- The carry guard `‖z_{j+1}‖ ≤ 1/201` at every step `j < jointStop`, eventually in the torus size
and the cutoff, on the selected charts and the coupling disc `|g| < d` (the shape of
`SharedRecurrence`). -/
def Packet9StagedCarryGuard {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) (d : ℝ) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      ∀ j < jointStop ⟨packet7C3SelectedChart P i, L, hL, M⟩,
        ‖zAt ⟨packet7C3SelectedChart P i, L, hL, M⟩ g (j + 1)‖ ≤ 1 / 201

/-- The guards of all steps `j < jointStop`, eventually, on the selected charts and the coupling
disc `|g| < d`. -/
def Packet9StagedSelectedGuards {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) (d : ℝ) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      StagedStepGuards ⟨packet7C3SelectedChart P i, L, hL, M⟩ g

/-- **The seed guard** (PROVEN): `‖z_0‖ ≤ 1/2` for every selected chart, every coupling `|g| < d`,
every large `L` and cutoff.  From the calibrated physical seed with `ρ = B = 1` and
`ε = 1 / (64 √1000)`. -/
theorem packet9StagedSeedGuard {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        ‖zAt ⟨packet7C3SelectedChart P i, L, hL, M⟩ g 0‖ ≤ 1 / 2 := by
  have h1000 : 0 < Real.sqrt 1000 := Real.sqrt_pos.2 (by norm_num)
  have hε : 0 < 1 / (64 * Real.sqrt 1000) := by positivity
  have hsmall : Real.sqrt 1000 * (1 / (64 * Real.sqrt 1000)) ≤ 1 / 64 := by
    apply le_of_eq
    field_simp
  obtain ⟨κ, hκ, d, hd, H⟩ := selectedFiniteWindow_ordinarySeedMass_read_on_disc P
    (1 / (64 * Real.sqrt 1000)) hε hsmall 1 1 le_rfl one_pos
  refine ⟨d, hd, fun i g hg => ?_⟩
  obtain ⟨M₀, E, _, _, _, _, hEv⟩ := H i g hg
  filter_upwards [hEv] with L hL h
  filter_upwards [hL h] with N hN
  obtain ⟨v, hz, _⟩ := hN
  exact hz

/-- **Both guards of every step below the joint stop** (PROVEN): the seed guard and the carry
guard give `‖z_j‖ ≤ 1/2` (at `j = 0` from the seed, at `j ≥ 1` from `‖z_j‖ ≤ 1/201`) and
`j + 1 < jointStop → ‖z_{j+1}‖ ≤ 1/201` for every `j < jointStop`, on a common disc. -/
theorem packet9StagedSelectedGuards_of_carry {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    {d₁ : ℝ} (hd₁ : 0 < d₁) (hcarry : Packet9StagedCarryGuard P d₁) :
    ∃ d > (0 : ℝ), Packet9StagedSelectedGuards P d := by
  obtain ⟨d₀, hd₀, hseed⟩ := packet9StagedSeedGuard P
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, fun i g hg => ?_⟩
  filter_upwards [hseed i g (hg.trans_le (min_le_left _ _)),
    hcarry i g (hg.trans_le (min_le_right _ _))] with L hL₀ hL₁ h
  filter_upwards [hL₀ h, hL₁ h] with M h₀ h₁ j hj
  refine ⟨?_, fun hj1 => h₁ j hj⟩
  cases j with
  | zero => exact h₀
  | succ j =>
    exact (h₁ j (lt_of_le_of_lt (Nat.le_succ j) hj)).trans (by norm_num)

/-- **The carry guard from the shared recurrence** (PROVEN): the second conjunct of the 
`finiteWindow_preStop_kineticSuccessors_of_p267SharedRecurrence`. -/
theorem packet9StagedCarryGuard_of_p267SharedRecurrence {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {v : ℝ // 0 < v}} {P : VacuumPacketOneMember W support s b}
    (h : P267SharedRecurrence P) : ∃ d > (0 : ℝ), Packet9StagedCarryGuard P d := by
  obtain ⟨d, hd, H⟩ := finiteWindow_preStop_kineticSuccessors_of_p267SharedRecurrence h
  refine ⟨d, hd, fun i g hg => ?_⟩
  filter_upwards [H i g hg] with L hL hL0
  filter_upwards [hL hL0] with M hM j hj
  exact (hM j hj).2.1

/-- **Both step guards from the shared recurrence** (PROVEN): `‖z_j‖ ≤ 1/2` and
`j + 1 < jointStop → ‖z_{j+1}‖ ≤ 1/201` for every `j < jointStop`, eventually, on a disc `|g| < d`
and on every selected chart. -/
theorem packet9StagedSelectedGuards_of_p267SharedRecurrence
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    {P : VacuumPacketOneMember W support s b} (h : P267SharedRecurrence P) :
    ∃ d > (0 : ℝ), Packet9StagedSelectedGuards P d := by
  obtain ⟨d₁, hd₁, hcarry⟩ := packet9StagedCarryGuard_of_p267SharedRecurrence h
  exact packet9StagedSelectedGuards_of_carry P hd₁ hcarry

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
