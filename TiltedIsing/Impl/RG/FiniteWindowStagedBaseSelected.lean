-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple
public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedGuards
import Mathlib.Tactic

/-! # The base-vertex contraction at stage `j + 1` on the selected charts 

The selected-chart form of `packet9StagedBaseContraction_of_read`: the read of the mixed connected
tuples as presentations (`Packet9StagedMixedTupleRead`) uses
`NativePositionRetainedSubset.coefficient` in `stagedRootFrameGeometry`, with root translation zero
and absolute retained positions. With the constants `B > 0`, `1 ≤ Γ ≤ 16 · 768/π²` of the rooted
tuple bound, the result gives `Packet9StagedBaseContraction` at `c₁ = 173/1200` for every ordinary
cap `t ≤ t₀ = 4 Γ / (3 B)`. The ordinary cap `stagedOrdinaryNuExt ≤ t` itself
(the registered obligation), the vacuum, the scalar-free base vertex and the disc cluster
bound remain explicit hypotheses. -/

@[expose] public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- **The read of the mixed connected tuples on the selected charts** (HEURISTIC / NOT proved: the
presentation bridge).  Quantifier order: the selected member `P`; absolute constants `B > 0`,
`1 ≤ Γ ≤ 16 · 768/π²`; then the chart `i`, the coupling `g`, the stage `j`, the torus size `L`, the
cutoff `N`, the field unit `H` and the Steiner constant `κ`; under the guards `‖z_j‖ ≤ 1/2`,
`‖z_{j+1}‖ ≤ 1/201` (through `stagedStepZ`), the side condition `1 ≤ 2^{-j} L`,
`H ≥ 20 √A_word`, `κ ≥ 0`: the window-level read `StagedMixedTupleRead`. -/
def Packet9StagedMixedTupleRead {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) : Prop :=
  ∃ B Γ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ Γ ≤ 16 * (768 / Real.pi ^ 2) ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ) (L : ℝ) (hL : 0 < L)
      (N : ℕ) (H κ : ℝ),
      ‖zAt ⟨packet7C3SelectedChart P i, L, hL, N⟩ g j‖ ≤ 1 / 2 →
      ‖stagedStepZ ⟨packet7C3SelectedChart P i, L, hL, N⟩ g j‖ ≤ 1 / 201 →
      1 ≤ ((2 : ℝ) ^ j)⁻¹ * L → 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ →
      StagedMixedTupleRead ⟨packet7C3SelectedChart P i, L, hL, N⟩ g j H κ B Γ

/-- **The base-vertex contraction at stage `j + 1` on the selected charts** (PROVEN UNDER FURTHER
ASSUMPTIONS: the read `Packet9StagedMixedTupleRead P`, the cluster bound `hb` on a complex disc in
the direction `P y`, and the ordinary cap `hcap` of the base vertex are hypotheses).  Quantifier
order: `P`; the cap threshold `t₀ > 0` (depending on `P` only: `t₀ = 4Γ/(3B)`); then the chart,
`g`, `j`, `L`, `N`, the profile `F`, the field unit `H ≥ 20 √A_word`, `κ ≥ 0`, `0 ≤ t ≤ t₀`, the
tame set `T`; the conclusion is `Packet9StagedBaseContraction` at `c₁ = 173/1200`. -/
theorem packet9StagedBaseContraction_of_selectedRead {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (hRead : Packet9StagedMixedTupleRead P) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ) (L : ℝ) (hL : 0 < L)
      (N : ℕ) {m : ℕ} (F : Fourier m) (H κ t : ℝ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      ‖zAt w g j‖ ≤ 1 / 2 → (j + 1 < jointStop w → ‖zAt w g (j + 1)‖ ≤ 1 / 201) →
      1 ≤ ((2 : ℝ) ^ j)⁻¹ * L → 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → 0 ≤ t → t ≤ t₀ →
      scalarPart (integrate (stagedStepCov w g j)
        (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0 →
      stagedOrdinaryNuExt w H κ j (packet9PreparedShellCoordinates w g F j 0) ≤
        ENNReal.ofReal t →
      packet9PreparedShellCoordinates w g F j 0 ∅ = 0 →
      ∀ T : Set (PreparedCoords w), T ⊆ PreparedTame w →
      (∀ y ∈ T, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ u : ℕ → ℝ,
          Summable u ∧ ∀ (n : ℕ) (s : ℂ), ‖s‖ < ρ →
            ‖stagedCumulantTest w g j U n (fun _ => packet9PreparedShellCoordinates w g F j 0 +
              s • stagedLowModeProjection w y)‖ ≤ u n) →
      Packet9StagedBaseContraction w g F H j (packet9StagedHfin H w) T (173 / 1200) := by
  obtain ⟨B, Γ, hB, hΓ, hΓ', hR⟩ := hRead
  refine ⟨4 * Γ / (3 * B), by positivity, ?_⟩
  intro i g j L hL N m F H κ t w hz0 hz hside hH hκ ht htt hvac hcap ha₀ T hT hb
  have hz1 := stagedStepZ_norm_le w g j hz
  refine packet9StagedBaseContraction_of_read w g F j hB (by linarith) ht ?_
    (hR i g j L hL N H κ hz0 hz1 hside hH hκ) hz1 hvac hcap ha₀ T hT hb
  rw [div_le_iff₀ (by positivity)]
  have : t * B ≤ 4 * Γ / (3 * B) * B := by gcongr
  have e : 4 * Γ / (3 * B) * B = 4 * Γ / 3 := by field_simp
  linarith

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
