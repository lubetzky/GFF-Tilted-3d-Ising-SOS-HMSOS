-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortWeight
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePin
import Mathlib.Tactic

/-! # Selected-line mass in the short covariance comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ENNReal

private theorem shortSigned_selectedMass_algebra
    {charge err W Q M t s scale g slotPrice : ℝ}
    (hcharge : 0 ≤ charge) (hW : 0 ≤ W) (hQ : 0 ≤ Q) (ht : 0 ≤ t)
    (hs : 0 < s) (hg : 0 ≤ g) (hp : 0 ≤ slotPrice)
    (activity f₁ f₂ : ℝ≥0∞)
    (hErr : err ≤ W * Q * M * t / s^2)
    (hScalar : ENNReal.ofReal (charge * M) ≤
      activity * ENNReal.ofReal (scale * g * slotPrice) / f₁ / f₂) :
    ENNReal.ofReal (charge * err) ≤ ENNReal.ofReal (scale / s^2) *
      (ENNReal.ofReal t * (ENNReal.ofReal (Q * g) *
        (ENNReal.ofReal slotPrice * (ENNReal.ofReal W * activity)))) / f₁ / f₂ := by
  have hCoef : 0 ≤ W * Q * t / s^2 := by positivity
  have hFactor : charge * (W * Q * M * t / s^2) =
      (W * Q * t / s^2) * (charge * M) := by ring
  have hProduct := mul_le_mul_of_nonneg_left hErr hcharge
  rw [hFactor] at hProduct
  refine (ENNReal.ofReal_le_ofReal hProduct).trans ?_
  rw [ENNReal.ofReal_mul hCoef]
  refine (mul_le_mul' le_rfl hScalar).trans_eq ?_
  have hDen : 0 < s^2 := pow_pos hs _
  have ha : ENNReal.ofReal (W * Q * t / s^2) =
      ENNReal.ofReal W * ENNReal.ofReal Q * ENNReal.ofReal t / ENNReal.ofReal (s^2) := by
    rw [ENNReal.ofReal_div_of_pos hDen, ENNReal.ofReal_mul (mul_nonneg hW hQ),
      ENNReal.ofReal_mul hW]
  have hb : ENNReal.ofReal (scale * g * slotPrice) =
      ENNReal.ofReal scale * ENNReal.ofReal g * ENNReal.ofReal slotPrice := by
    rw [ENNReal.ofReal_mul' hp, ENNReal.ofReal_mul' hg]
  rw [ha, hb, ENNReal.ofReal_div_of_pos hDen, ENNReal.ofReal_mul hQ]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- Convert the weighted short chart bound and the charged scalar bound into
one normalized selected-line estimate. Keep the scalar degree price and
the receiving degree price separate for the fixed-allocation count, and
retain the source and connected factorials. -/
theorem physicalT3_uvSmoothChart_shortSignedNorm_le_selectedMass
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} {m : ℕ}
    (word : Fin (m+1) → E) (i : PhysicalT3UVChartFibre T word)
    {κ s t M scale price charge err : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hcharge : 0 ≤ charge) (hprice : 0 ≤ price)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) _ ℂ)
    (activity : Fin (i.1 + 1) → ℝ≥0∞) :
    let Γ := torusFirstStepModePeriodLattice T
    let P := i.2.2.1.val
    let h : UVNativeTupleHistory P := i.2.2.2
    let mode := torusFirstStepModeQuotientEquiv T
    let src j := mode (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (word j).val)).1.val.1
    let emit j := mode (h.emitter j).2.1
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords P)
    let role := firstTreeChoiceRole (fun u => (label u).2 != 0) h.1.val
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.1.property
    err ≤ Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim src emit))) *
      M * t^h.degree / s^2 →
    ENNReal.ofReal (charge * M) ≤ (∏ v, activity v) *
      ENNReal.ofReal (scale * ‖contractionCovarianceProduct (C.submatrix b w) h.2.2.val‖ *
        price^(h.degree + i.1)) / ((i.1+1).factorial : ℝ≥0∞) /
      ((m+1).factorial : ℝ≥0∞) →
    ENNReal.ofReal (charge * err) ≤
      (ENNReal.ofReal (scale / s^2) *
        (ENNReal.ofReal (t^h.degree) *
          (h.selectedMass (κ * Real.sqrt s) C *
            (ENNReal.ofReal (price^(h.degree + i.1)) *
              ∏ v, (ENNReal.ofReal (Real.exp (2 * κ * Real.sqrt s *
                (torusFirstTreesInputSupport (P v)).card)) * activity v))))) /
        ((i.1+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) := by
  intro Γ P h mode src emit label role b w hErr hScalar
  let weight v := Real.exp (2 * κ * Real.sqrt s * (torusFirstTreesInputSupport (P v)).card)
  let W := ∏ v, weight v
  let Q := h.selectedReserve (κ * Real.sqrt s)
  let n := h.degree
  let g := ‖contractionCovarianceProduct (C.submatrix b w) h.2.2.val‖
  have hW : 0 ≤ W := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hQ : 0 ≤ Q := UVNativeTupleHistory.selectedReserve_nonneg _ _
  have htPow : 0 ≤ t^n := pow_nonneg ht _
  have hPoint := hErr.trans (physicalT3_uvSmoothChart_shortWeight_le word i hκ hs.le ht hM)
  have hMass : h.selectedMass (κ * Real.sqrt s) C = ENNReal.ofReal (Q * g) :=
    UVNativeTupleHistory.selectedMass_eq _ _ _
  rw [hMass, Finset.prod_mul_distrib,
    ← ENNReal.ofReal_prod_of_nonneg (fun v _ => Real.exp_nonneg _)]
  have hErr' : err ≤ W * Q * M * t^n / s^2 := hPoint
  have hg : 0 ≤ g := norm_nonneg _
  have hp : 0 ≤ price^(n + i.1) := pow_nonneg hprice _
  have hScalar' : ENNReal.ofReal (charge * M) ≤
      (∏ v, activity v) * ENNReal.ofReal (scale * g * price^(n + i.1)) /
        ((i.1+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) := hScalar
  exact shortSigned_selectedMass_algebra hcharge hW hQ htPow hs hg hp _ _ _ hErr' hScalar'

end TiltedIsing.Impl.RG.Packet3
