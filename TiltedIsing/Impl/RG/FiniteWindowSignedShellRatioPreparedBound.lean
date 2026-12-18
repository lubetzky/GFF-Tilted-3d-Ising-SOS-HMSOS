-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioInputCost
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioKineticCost
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioFieldMass
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioPreparation
import Mathlib.Tactic

/-! # Prepared input differences with an ordinary field reserve -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The incoming-action difference and the unit kinetic counterterm can be
priced at weight `H`. The unit kinetic cost is at most `4 * H^2`. At weight `H / 2` the subtraction costs one power
of the change in ratio, and the old prepared input pays for its change of
field division. The statement uses the physical preparation at both ratios. -/
theorem packet9SignedShell_preparation_difference_cost_le
    (w : Window) (H κ : ℝ) (j : ℕ) (z y : ℂ) (hz : ‖z‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2)
    (V W : Alg (irDim (packet7InitialRadius w.D) w.L)) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let coord (A : Alg (irDim c w.L)) : PreparedCoords w := fun S => (basis _).coord S A
    let X := coord (gmt20NativeShellInput P c w.L z V)
    let Y := coord (gmt20NativeShellInput P c w.L y W)
    stagedOrdinaryNuExt w (H / 2) κ j (X - Y) ≤
      stagedOrdinaryNuExt w H κ j (coord (V - W)) +
      ‖z - y‖ₑ * ENNReal.ofReal (4 * H^2) +
      ENNReal.ofReal (2 * ‖z - y‖) * stagedOrdinaryNuExt w H κ j Y := by
  intro P c coord X Y
  let K := localQuadratic c w.L (fun _ => 0) (fun f =>
    ((1 : ℂ) * Complex.I * P.sqrtDisc, -(1 : ℂ) * ((f : ℤ) : ℂ) * P.sqrtDisc))
  let cost := stagedOrdinaryNuExt w H κ j
  let costSmall := stagedOrdinaryNuExt w (H / 2) κ j
  let divide := stagedFieldDivision w (1 + z)⁻¹
  let changeOld := stagedFieldDivision w ((1 + z)⁻¹ * (1 + y)) Y - Y
  have hyNe : 1 + y ≠ 0 := by
    intro he
    have h := norm_sub_le (1 + y) y
    rw [add_sub_cancel_right, norm_one, he, norm_zero, zero_add] at h
    linarith
  have hSplit : X - Y = divide (coord (V - W) + (y - z) • coord K) + changeOld := by
    funext S
    have h := packet9SignedShell_preparation_coord_sub P c w.L z y V W S hyNe
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, X, Y, coord,
      divide, changeOld, stagedFieldDivision_apply] at *
    dsimp only [c, K] at h ⊢
    simp only [map_sub] at h ⊢
    rw [h]
    ring
  have hKin : cost ((y - z) • coord K) ≤ ‖z - y‖ₑ * cost (coord K) := by
    by_cases h : y - z = 0
    · rw [h, zero_smul]
      exact (stagedOrdinaryNuExt_le w H κ j [] (by simp [stagedOrdinaryListValue])).trans
        zero_le
    · have hPrice := stagedOrdinaryNuExt_smul_le w H κ j (y - z) h (coord K)
      rwa [← ofReal_norm, norm_sub_rev y z, ofReal_norm] at hPrice
  rw [hSplit]
  change costSmall (divide (coord (V - W) + (y - z) • coord K) + changeOld) ≤ _
  refine (stagedOrdinaryNuExt_add_le w (H / 2) κ j _ _).trans (add_le_add ?_ ?_)
  · refine (stagedOrdinaryNuExt_fieldDivision_le w H κ j _ ?_ _).trans ?_
    · exact (inverseRatio_norm_le_two hz).trans (by norm_num)
    · refine (stagedOrdinaryNuExt_add_le w H κ j _ _).trans (add_le_add le_rfl (hKin.trans ?_))
      exact mul_le_mul' le_rfl (stagedOrdinaryNuExt_unitKinetic_le w H κ j)
  · exact stagedOrdinaryNuExt_fieldChange_atRatio_le w H κ j z y hz hy Y

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
