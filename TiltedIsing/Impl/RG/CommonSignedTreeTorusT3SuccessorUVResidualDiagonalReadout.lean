-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMaskedGaussianUVSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWaveLimit
import Mathlib.Tactic

/-! # The plane symbol of the shell-zero residual diagonal trace -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- Relative-momentum symbol of the compensated quadratic tested by the
first native shell. The absorbed correction implements one inverse jet
factor on the quadratic insertion. -/
@[expose] noncomputable def uvResidualDiagonalTraceSymbol
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (hist : ConditionalRenormalizedTreesHistoryCoordinates 0)
    (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  let a := vacuumPlanarSectionJet P w q
  let c := physicalTorusUVLocalCorrection P O 0 w q
  let g := criticalComplexShells (physicalNativeShellChart (movingNativeChart O))
    (physicalShellRatio hist) false 0 w q
  a * (1 - c * a) * g

/-- On the contracted mode the native cutoff implies the outer mask.
On every omitted mode the shell multiplier vanishes. The resulting
trace samples the same compensated symbol at every shifted momentum. -/
theorem uvResidualDiagonalTrace_eq_symbol_sample_of_ne_zero
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (hist : ConditionalRenormalizedTreesHistoryCoordinates 0) (i : Fin G.modes)
    (hd : physicalTorusUVJetFactor G S O 0 i ≠ 0) :
    let A := movingNativeChart O
    let H := physicalTorusGridMatrix G A 0 hist
    let q := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (G.grid i)
    preparedUVResidualDiagonal G S O 0 i * H i i =
      uvResidualDiagonalTraceSymbol (sourceFastSetup S.family S.member) O hist (G.grid i).1 q := by
  intro A H q
  let D := physicalNativeShellChart A
  let w := (G.grid i).1
  let P := sourceFastSetup S.family S.member
  let a := vacuumPlanarSectionJet P w q
  let b := vacuumPlanarSectionDiagonal O 0 w q
  let g := criticalComplexShells D (physicalShellRatio hist) false 0 w q
  let m (B : AdaptedInfraredCutoffData) :=
    finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist B) ∘ G.grid
  let keep (B : AdaptedInfraredCutoffData) j := coefficientRgRetainedCutoffModes B j (m B)
  have hH : H i i = g := by
    dsimp only [H]
    rw [physicalTorusGridMatrix_eq_grid, finiteVolumeBBFGridCovariance, Matrix.diagonal_apply_eq]
    rfl
  rw [hH]
  change (if i ∈ keep O 0 ∧ i ∈ keep D 0 then
    witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) /
      physicalTorusUVJetFactor G S O 0 i else 0) * g =
    a * (1 - physicalTorusUVLocalCorrection P O 0 w q * a) * g
  by_cases hi : i ∈ keep D 0
  · have ho : i ∈ keep O 0 := vacuumPlanarSpatial_fieldNativeMask_subset_outer G O 0 hi
    have hν : nativeAdaptedInfraredCutoff A 0 q ≠ 0 := (Finset.mem_filter.mp hi).2
    have hχ : 0 < adaptedInfraredCutoff O 0 q := by
      rw [movingNativeChart_outer_plateau O 0 q hν]
      exact one_pos
    have hcut := physicalTorusUVOuterCutoff_eq_of_physicalChart S.family S.member O hO
    have hj : witnessMovingCompensatingJet P
        (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) = a :=
      S.compensatingJet_eq_activeFlavourJet_of_chart O (congrFun hO.2.1)
        (congrFun hcut) (G.grid i) hχ
    have hden : 1 + b * a = physicalTorusUVJetFactor G S O 0 i :=
      vacuumPlanarSpatial_fieldGridDenominator_eq_jetFactor G S O hO 0 i
    have hne : 1 + b * a ≠ 0 := hden.trans_ne hd
    have hc : b / (1 + b * a) = physicalTorusUVLocalCorrection P O 0 w q :=
      vacuumPlanarSectionDiagonal_absorb P O 0 w q
    rw [ite_eq_left ⟨ho, hi⟩, hj, ← hden, ← hc]
    have hrec : 1 - b / (1 + b * a) * a = (1 : ℂ) / (1 + b * a) := by
      rw [div_mul_eq_mul_div]
      calc
        _ = (1 + b * a) / (1 + b * a) - (b * a) / (1 + b * a) := by rw [div_self hne]
        _ = _ := by rw [← sub_div, add_sub_cancel_right]
    rw [hrec, mul_one_div]
  · have h₀ : adaptedInfraredCutoff D 0 q = 0 := by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    have h₁ : adaptedInfraredCutoff D 1 q = 0 := by
      by_contra hn
      exact hi (coefficientRgRetainedCutoffModes_succ_subset D 0 (m D)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    have hg : g = 0 := by
      simp [g, criticalComplexShells, jetWickAdaptedRunningMultiplier,
        adaptedInfraredShellCutoff, h₀, h₁]
    rw [hg, mul_zero, mul_zero]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
