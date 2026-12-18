-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedMassMomentum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import TiltedIsing.Impl.Reference.PlaneSlotConstSelected

/-! # A common transfer band on the member -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter
open TiltedIsing.Impl.Reference.Packet7R1

/-- The selected scale and support give a positive source transfer radius
uniform over every chart in the same member. -/
theorem routeB_massBand_le_selectedGap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (i : W.weights) (y : DressedSourceParameter s.val b) :
    let A := P.O i y
    s.val / support ≤ momentumTorusDistance (A.shell.p 0) (A.shell.p 1) / 8 := by
  intro A
  let e : ℝ × ℝ := (1,0)
  have he : ‖e‖ = 1 := by simp [e, Prod.norm_def]
  have hMap : ‖A.A.toContinuousLinearMap‖ ≤ 2 * support :=
    (packet7C3SelectedChart_A_norm_le P (i,y)).2
  have hForward : ‖A.A e‖ ≤ 2 * support := by
    have h := A.A.toContinuousLinearMap.le_opNorm e
    simpa only [ContinuousLinearEquiv.coe_coe, he, mul_one] using h.trans (by rwa [he, mul_one])
  have hInverse := A.A.symm.toContinuousLinearMap.le_opNorm (A.A e)
  rw [ContinuousLinearEquiv.coe_coe, A.A.symm_apply_apply, he] at hInverse
  have hOne : 1 ≤ ‖A.A.symm.toContinuousLinearMap‖ * (2 * support) :=
    hInverse.trans (mul_le_mul_of_nonneg_left hForward (norm_nonneg _))
  have hRate : s.val / support ≤ 2 * s.val * ‖A.A.symm.toContinuousLinearMap‖ := by
    apply (div_le_iff₀ hsupport).mpr
    have h := mul_le_mul_of_nonneg_left hOne s.property.le
    linarith only [h, show (2 * s.val * ‖A.A.symm.toContinuousLinearMap‖) * support =
      s.val * (‖A.A.symm.toContinuousLinearMap‖ * (2 * support)) by ring]
  have hSep := A.adapted_separation_margin
  change 2 * A.shell.dStar.val * ‖A.A.symm.toContinuousLinearMap‖ <
    momentumTorusDistance (A.shell.p 0) (A.shell.p 1) / 8 at hSep
  have hScale : A.shell.dStar.val = s.val := congrArg Subtype.val (P.chart i y).1
  rw [hScale] at hSep
  exact hRate.trans hSep.le

/-- One radius chosen on the selection excludes every mixed local
source resonance at every native shell and every selected temperature. -/
theorem routeB_mixedLocalMomentum_ne_reciprocal_on_selectedBand
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    (S : P188.Selection F W support) :
    let r := S.s.val / support.val
    0 < r ∧ P188.Along S fun _ T =>
      ∀ j (v u : Fin 2), v ≠ u → ∀ qB qW p : ℝ × ℝ,
        momentumNorm (T.native.A qB) ≤ 2 * infraredScale T.native.shell j →
        momentumNorm (T.native.A qW) ≤ 2 * infraredScale T.native.shell j →
        ‖p‖ ≤ r → ¬ InfraredReciprocalMomentum
          ((T.native.shell.p v - T.native.shell.p u) + (qB - qW) + p) := by
  intro r
  refine ⟨div_pos S.s.property support.property, Eventually.of_forall fun β hβ ξ i sites => ?_⟩
  intro j v u hvu qB qW p hB hW hp
  let T := P188.run S β hβ ξ i sites
  have hGap : r ≤ momentumTorusDistance (T.outer.shell.p 0) (T.outer.shell.p 1) / 8 :=
    routeB_massBand_le_selectedGap S.P support.property i T.parameter
  exact routeB_mixedLocalMomentum_ne_reciprocal_on_halfChart T.outer j hvu qB qW p
    hB hW (hp.trans hGap)

end TiltedIsing.Impl.RG.Weak51
