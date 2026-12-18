-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSourceSymmetry
public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVRotation
import all TiltedIsing.Impl.Reference.NativeSourceSymmetry
import all TiltedIsing.Impl.Reference.C3QuarticPhaseModes
import all TiltedIsing.Impl.Reference.SelectedOrdinaryModePhase
import all TiltedIsing.Impl.Reference.SelectedOrdinaryMomentumAction

/-! # Quarter-turn symmetry on a common disc for the native columns -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- The ordinary UV restart and the marked transfer use the same rotation
of the finite antiperiodic grid and the same phase on plus fields. -/
theorem nativeQuarterTurnAction_eq_packet7C3QuarterTurnMap {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) :
    nativeQuarterTurnAction hc hL = packet7C3QuarterTurnMap hc hL := by
  rfl

/-- The marked transfer commutes with the quarter-turn on one disc over
all selected charts. The ordinary potential on that disc has the
compact-width UV restart symmetry. -/
theorem selectedNativeReceivingTransfer_quarterTurn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ (packet7InitialRadius D / 2) * L →
        ∀ (j : ℕ) (x : Alg (irDim (packet7InitialRadius D) L)),
          packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL
              (nativeReceivingTransfer D g L j x) =
            nativeReceivingTransfer D g L j
              (packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL x) := by
  obtain ⟨d, hd, H⟩ := nativeSelectedPotential_quarterTurn P
  refine ⟨d, hd, ?_⟩
  intro i g hg D L hL hSide j x
  have hc := packet7InitialRadius_pos D
  have hV := H i g hg L hL hSide j
  rw [nativeQuarterTurnAction_eq_packet7C3QuarterTurnMap] at hV
  simp only [nativeReceivingTransfer, nativeSourceTransfer, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  apply algHom_comm_logInsertion_shell _ _ _ _ (quarterTurn_scalarPart hc hL)
    (quarterTurn_shellCovariance _ hc hL _ _) (quarterTurn_substitute hc hL)
    (quarterTurn_rescaleEven hc hL _)
  rw [quarterTurn_expTrunc, quarterTurn_substitute, quarterTurn_shellInput]
  exact congrArg (fun V => expTrunc (substitute (gmt20NativeShellInput _ _ L _ V))) hV

end TiltedIsing.Impl.Reference.Packet7R1
