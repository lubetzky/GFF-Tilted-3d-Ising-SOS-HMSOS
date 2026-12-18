-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseBridge
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseVacuum
import Mathlib.Tactic

/-! # The base-vertex contraction from the value half and the cluster bound 

The remaining analytic inputs of `Packet9StagedBaseContraction` at stage `j + 1` are named here:

* `Packet9StagedMixedValueRead P` (`FiniteWindowStagedBaseBridge`): the value half of the
 presentation bridge on the root-frame coefficients, supplied by
 `packet9StagedMixedValueRead_holds`;
* `Packet9StagedClusterBound P` (below): the disc cluster bound `hb` of
 `stagedUndividedStep_fderiv_coord_hasSum` at every tame direction, from the ordinary cap of the base
 vertex, supplied by `packet9StagedClusterBound_of_fieldWeightFloor` under the named labelled
 field-weight floor;
* the ordinary cap itself (the obligation) and `a₀ ∅ = 0` stay hypotheses of the conclusion;
* the vacuum is supplied from `Packet9JointStopVacua` through `stagedBaseVacuum_ne_zero`
 (`FiniteWindowStagedBaseVacuum`, proved): here the hypothesis is `W_{j+1}(0)` has nonzero
 scalar part, `j < jointStop`. -/

@[expose] public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- **The disc cluster bound from the ordinary cap** . Quantifier
order: the selected member `P`; a cap threshold `t₁ > 0` (depending on `P` only); then the chart `i`,
`g`, `j`, `L`, `N`, the profile `F`, the field unit `H ≥ 20 √A_word`, `κ ≥ 0`, `0 ≤ t ≤ t₁`; under the
guards and the vacuum, the ordinary cap `stagedOrdinaryNuExt (U_j 0) ≤ t` and `a₀ ∅ = 0`: every
tame direction `y` has a radius `ρ > 0` such that, for every coordinate `U`, the order-`n` terms
`‖κ_n(a₀ + s P y)_U‖`, `‖s‖ < ρ`, are bounded by a summable sequence. -/
def Packet9StagedClusterBound {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) : Prop :=
  ∃ t₁ : ℝ, 0 < t₁ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ) (L : ℝ) (hL : 0 < L)
      (N : ℕ) {m : ℕ} (F : Fourier m) (H κ t : ℝ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      ‖zAt w g j‖ ≤ 1 / 2 → (j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201) →
      1 ≤ ((2 : ℝ) ^ j)⁻¹ * L → 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → 0 ≤ t → t ≤ t₁ →
      scalarPart (integrate (stagedStepCov w g j)
        (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0 →
      stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤
        ENNReal.ofReal t →
      packet9PreparedShellCoordinates w g F j 0 ∅ = 0 →
      ∀ T : Set (PreparedCoords w), T ⊆ PreparedTame w →
      ∀ y ∈ T, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ u : ℕ → ℝ,
          Summable u ∧ ∀ (n : ℕ) (s : ℂ), ‖s‖ < ρ →
            ‖stagedCumulantTest w g j U n (fun _ => packet9PreparedShellCoordinates w g F j 0 +
              s • stagedLowModeProjection w y)‖ ≤ u n

/-- **The base-vertex contraction at stage `j + 1` from the value half and the cluster bound**
(PROVEN UNDER FURTHER ASSUMPTIONS: `Packet9StagedMixedValueRead P` and `Packet9StagedClusterBound P`
are hypotheses, and so are the nonvanishing vacuum scalar of `W_{j+1}(0)`, the ordinary cap and
`a₀ ∅ = 0`).  Quantifier order: `P`; a cap threshold `t₀ > 0` (depending on `P` only); then the
chart, `g`, `j < jointStop`, `L`, `N`, the profile `F`, `H ≥ 20 √A_word`, `κ ≥ 0`, `0 ≤ t ≤ t₀`, the
tame set `T`: `Packet9StagedBaseContraction` at `c₁ = 173/1200`. -/
theorem packet9StagedBaseContraction_of_value_cluster {Ws : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b)
    (hval : Packet9StagedMixedValueRead P) (hcl : Packet9StagedClusterBound P) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ) (L : ℝ) (hL : 0 < L)
      (N : ℕ) {m : ℕ} (F : Fourier m) (H κ t : ℝ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      j < jointStop w → ‖zAt w g j‖ ≤ 1 / 2 →
      (j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201) →
      1 ≤ ((2 : ℝ) ^ j)⁻¹ * L → 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → 0 ≤ t → t ≤ t₀ →
      scalarPart (W w g F (j + 1) 0) ≠ 0 →
      stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤
        ENNReal.ofReal t →
      packet9PreparedShellCoordinates w g F j 0 ∅ = 0 →
      ∀ T : Set (PreparedCoords w), T ⊆ PreparedTame w →
      Packet9StagedBaseContraction w g F H j (packet9StagedHfin H w) T (173 / 1200) := by
  obtain ⟨t₀, ht₀, hbase⟩ := packet9StagedBaseContraction_of_value P hval
  obtain ⟨t₁, ht₁, hclu⟩ := hcl
  refine ⟨min t₀ t₁, lt_min ht₀ ht₁, ?_⟩
  intro i g j L hL N m F H κ t w hj hz0 hz hside hH hκ ht htt hv hcap ha₀ T hT
  have hvac := stagedBaseVacuum_ne_zero w g F j hj hv
  exact hbase i g j L hL N F H κ t hz0 hz hside hH hκ ht (htt.trans (min_le_left _ _)) hvac hcap ha₀
    T hT (hclu i g j L hL N F H κ t hz0 hz hside hH hκ ht (htt.trans (min_le_right _ _)) hvac hcap
      ha₀ T hT)

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
