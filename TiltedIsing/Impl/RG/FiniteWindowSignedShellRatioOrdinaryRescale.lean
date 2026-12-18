-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
import TiltedIsing.Impl.Reference.SelectedOrdinaryScaledOrders
import Mathlib.Tactic

/-! # Engineering units of the outgoing ordinary words -/

public section

open MeasureTheory TiltedIsing.Impl.Reference
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open Packet7R1

/-- In the next shell's ordinary mass, field division uses the degree weight
`H * Real.sqrt (‖d‖ / 2)` at the incoming scale. The area factor costs
`4 / R^2` and the outgoing derivative weights are bounded by the incoming ones. -/
theorem stagedOrdinaryMass_succ_smul_le
    (w : Window) (H κ : ℝ) (hH : 0 ≤ H) (hκ : 0 ≤ κ) (j : ℕ)
    {n : ℕ} (hn : 0 < n) (hEven : Even n) (dirs : Fin n → List (Fin 2))
    (d : ℂ) (U : VM n 0) :
    let R := stagedScale j
    let a := H * Real.sqrt (‖d‖/2)
    stagedOrdinaryMass w H κ (j+1) dirs ((d^(n/2)) • U) ≤
      ENNReal.ofReal (4/R^2) *
        (ENNReal.ofReal ((a * Real.sqrt R)^n * R^(ordinaryJetOrder dirs)) *
          stagedAnchoredVariation w κ R (stagedScale_pos j) U) := by
  intro R a
  let T := packet7InitialRadius w.D / 2 * w.L
  let J := ordinaryJetOrder dirs
  have hR := stagedScale_pos j
  have hT := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let M := stagedAnchoredVariation w κ R hR U
  let M' := ∫⁻ x : Pos n 0, referenceUV_torusSteinerWeight ((R/2)*T) κ (fun l => (R/2) • x l)
    ∂((d^(n/2)) • U).variation
  have hDiv := selectedOrdinary_weightedFieldDivision_le hn hEven T R κ H hT hR hκ hH d U
  change ENNReal.ofReal (H^n * (Real.sqrt (R/2))^n / (R/2)^2) * M' ≤
    ENNReal.ofReal (4/R^2) * (ENNReal.ofReal (a^n * (Real.sqrt R)^n) * M) at hDiv
  have hNext : stagedOrdinaryMass w H κ (j+1) dirs ((d^(n/2)) • U) =
      ENNReal.ofReal ((R/2)^J) * (ENNReal.ofReal (H^n * (Real.sqrt (R/2))^n / (R/2)^2) * M') := by
    simp only [stagedOrdinaryMass, stagedAnchoredVariation, stagedScale_succ]
    change ENNReal.ofReal ((H * Real.sqrt (R/2))^n * (R/2)^J) *
      ENNReal.ofReal (((R/2)^2)⁻¹) * M' = _
    rw [← mul_assoc (ENNReal.ofReal ((R/2)^J)), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [mul_pow, div_eq_mul_inv]
    ring
  rw [hNext]
  have hHalf : R / 2 ≤ R := half_le_self hR.le
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity : 0 ≤ R/2)
    hHalf J)) hDiv).trans_eq ?_
  rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal (R^J)),
    ← ENNReal.ofReal_mul (pow_nonneg hR.le J), mul_pow]
  congr 2
  apply congrArg ENNReal.ofReal
  dsimp only [a, R, J]
  rw [mul_pow, mul_pow]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
