-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioKineticCost
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioInputCost
import TiltedIsing.Impl.Reference.C3SeedPreparedKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget

/-! # Kinetic subtraction after the divided signed field log -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The ordinary cost after preparing the next shell is bounded by the
cost of the divided incoming field log plus the four kinetic atoms.
The latter bound is uniform in the period and shell. -/
theorem packet9SignedShell_preparedCost_le_of_dividedCost (w : Window) (H κ : ℝ) (j : ℕ)
    (z : ℂ) (hz : ‖z‖ ≤ 1/2) (V : Alg (irDim (packet7InitialRadius w.D) w.L)) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let coord (A : Alg (irDim c w.L)) : PreparedCoords w := fun S => (basis _).coord S A
    stagedOrdinaryNuExt w H κ j (coord (gmt20NativeShellInput P c w.L z V)) ≤
      stagedOrdinaryNuExt w H κ j (stagedFieldDivision w (1+z)⁻¹ (coord V)) +
        ENNReal.ofReal (8*H^2) := by
  classical
  intro P c coord
  let d := (1+z)⁻¹
  let K := localQuadratic c w.L (fun _ => 0) (fun f =>
    ((1 : ℂ) * Complex.I * P.sqrtDisc, -(1 : ℂ) * ((f : ℤ) : ℂ) * P.sqrtDisc))
  let D := stagedFieldDivision w d
  have hSplit : coord (gmt20NativeShellInput P c w.L z V) = D (coord V) + (-z) • D (coord K) := by
    funext S
    change (basis _).coord S (gmt20NativeShellInput P c w.L z V) = _
    have hKin : ((w.L : ℂ)^2)⁻¹ * (∑ a : IRPair c w.L,
        if {phiIdx (irEquiv c w.L a) false, phiIdx (irEquiv c w.L a) true} = S then
          z * P.dispersion a.2 (P.modeMomentum w.L a.1.val) else 0) = z * (basis _).coord S K := by
      dsimp only [K]
      rw [packet7C3Kinetic_coord_eq_sum P c w.L 1 S, mul_left_comm z]
      congr 1
      simp only [Finset.mul_sum, one_mul, mul_ite, mul_zero]
    rw [packet7C3Prepared_coord_eq_sub_kinetic, hKin]
    simp only [D, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stagedFieldDivision_apply, coord]
    ring
  have hD : ‖d‖ ≤ 4 := (inverseRatio_norm_le_two hz).trans (by norm_num)
  have hK : stagedOrdinaryNuExt w H κ j (D (coord K)) ≤ ENNReal.ofReal (16*H^2) := by
    have h := stagedOrdinaryNuExt_fieldDivision_le w (2*H) κ j d hD (coord K)
    rw [mul_div_cancel_left₀ H (by norm_num : (2 : ℝ) ≠ 0)] at h
    refine h.trans ((stagedOrdinaryNuExt_unitKinetic_le w (2*H) κ j).trans_eq ?_)
    congr 1
    ring
  rw [hSplit]
  refine (stagedOrdinaryNuExt_add_le w H κ j _ _).trans (add_le_add le_rfl ?_)
  by_cases h : -z = 0
  · rw [h, zero_smul]
    exact (stagedOrdinaryNuExt_le w H κ j [] (by simp [stagedOrdinaryListValue])).trans zero_le
  · refine (stagedOrdinaryNuExt_smul_le w H κ j (-z) h _).trans ((mul_le_mul' le_rfl hK).trans ?_)
    rw [← ofReal_norm, norm_neg, ← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ 16*H^2)]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
