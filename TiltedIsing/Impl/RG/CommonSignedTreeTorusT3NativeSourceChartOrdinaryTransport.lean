-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceClasses
import TiltedIsing.Impl.Transfer.LastModeMovingActiveClassReadout
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

/-- Changing the planar ordinary input within its active action also
changes the center of the finite chart by the same inactive difference.
The shifted chart retains the prepared polynomial and the exact error. -/
theorem physicalT3_nativePreparedChart_transport_of_ordinaryAction
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (j : ℕ) {κ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) {K L : JetKernel D.shell.p}
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    (hClass : (sourceRGActionSetoid D j).r K L)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) (hU : WitnessGridChartBalanced U) :
    let B := G.periodize D hκ hρ j K hK
    let W := G.periodize D hκ hρ j L hL
    let Q := U + (W - B)
    let P := ExteriorAlgebra.map (G.projection D j)
    let read := G.read D κ ρ j
    WitnessGridChartBalanced Q ∧ P (read Q) = P (read U) ∧
      ‖Q - W‖ = ‖U - B‖ ∧ ‖Q‖ ≤ ‖W‖ + ‖U - B‖ := by
  intro B W Q P read
  let Γ := torusFirstStepModePeriodLattice T
  let θ := physicalTorusBoundary G
  let τ := G.flavorTwist D
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  have hτ : ∀ w x, ‖τ w x‖ = 1 := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hProj (a : Fin 4) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ)
      (ha : ¬ momentumNorm (D.A (finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ))) ≤ 2*s) :
      G.projection D j (finiteVolumeBBFGridField Γ G.grid a χ) = 0 := by
    let q := finiteVolumeBBFGridMomentum Γ τ ∘ G.grid
    let i := G.grid.symm (infraredLabelFlavor a, χ)
    have hq : q i = finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ) := by simp [q, i]
    have hmem : i ∉ coefficientRgRetainedCutoffModes D j q := by
      intro hi
      have hh := coefficientRgRetainedCutoffModes_subset_adaptedActiveModes D j q hi
      exact ha (hq ▸ (Finset.mem_filter.mp hh).2)
    change finiteVolumeActiveModeProjection (coefficientRgRetainedCutoffModes D j q)
      (if a.val % 2 = 0 then (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ • blackVector i else whiteVector i) = 0
    split_ifs <;> simp [hmem]
  have hEq : P (read B) = P (read W) :=
    lastMode_periodizedChart_activeReadout_eq_of_actionClass Γ D j τ hτ G.grid
      (G.projection D j) hProj hκ hρ hs hK hL hClass
  have hBal (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ s) :
      WitnessGridChartBalanced (G.periodize D hκ hρ j K hK) :=
    witnessGridChart_periodizedChart_balanced K Γ
      (fun _ a i => finiteVolumeBBFGridRowPhase Γ τ (a i.succ).1)
      (fun _ a i x => finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p θ hθ (a i.succ).1 x)
      κ ρ s hκ hρ hs hK
  have hSum : Q + B = U + W := by dsimp only [Q]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a ha x
    simp only [Q, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply,
      hU n a ha x, hBal K hK n a ha x, hBal L hL n a ha x, B, W, sub_zero, add_zero]
  · have hAdd X Y : read (X + Y) = read X + read Y :=
      finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ G.grid κ ρ s X Y
    have h := congrArg (fun X => P (read X)) hSum
    simp only [hAdd, map_add, hEq] at h
    exact add_right_cancel h
  · rw [show Q - W = U - B by dsimp only [Q]; abel]
  · rw [show Q = W + (U - B) by dsimp only [Q]; abel]
    exact norm_add_le _ _

end TiltedIsing.Impl.RG.Packet3
