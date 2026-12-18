-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOnsiteJet
import Mathlib.Tactic

/-! # The same local input in position and momentum coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- The coefficient of each onsite term of the window compensator is
the corresponding coefficient of the actual compensated bulk input. -/
theorem vacuumPlanarSpatial_compensatingJet_eq_localize
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ) :
    JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y) =
      JetKernel.finSum (fun i : Fin 2 × Option (Fin 2) =>
        jetLocalQuadratic p i.1 (i.2.elim JetMultiIndex.zero JetMultiIndex.unit)
          (lastMode_compensatingJetCoefficient P i.1 i.2)) := by
  have hzero (w : Fin 2) :
      lastMode_compensatingJetCoefficient P w none =
        (P.s0.val : ℂ) * (coefficientRgCompensatingJet P.y).nu w := by
    fin_cases w <;> simp [lastMode_compensatingJetCoefficient, coefficientRgCompensatingJet,
      star_mul, Complex.conj_ofReal, mul_comm]
  have hone (w a : Fin 2) :
      lastMode_compensatingJetCoefficient P w (some a) =
        Complex.I * (coefficientRgCompensatingJet P.y).slope w a := rfl
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum,
    Fintype.sum_prod_type, Fintype.sum_option, hzero, hone, Option.elim_none, Option.elim_some]
  have hz : (jetLocalQuartic p (coefficientRgCompensatingJet P.y).quartic).value n a x = 0 := by
    simp only [coefficientRgCompensatingJet, jetLocalQuartic, JetKernel.onsite]
    split_ifs <;> simp
  rw [hz, add_zero, Finset.sum_add_distrib]

end TiltedIsing.Impl.RG.Packet3

