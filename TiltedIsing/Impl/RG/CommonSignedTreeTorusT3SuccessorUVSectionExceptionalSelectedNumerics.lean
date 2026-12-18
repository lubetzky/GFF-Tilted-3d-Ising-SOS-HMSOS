-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalSelectedInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalActivityScale
import Mathlib.Tactic

/-! # Numerical reserves for the selected exceptional omission profile -/

public section

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The selected moving source scale is nonnegative at every temperature. -/
theorem s8ExceptionalMovingScale_nonneg
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (β : ℝ) :
    0 ≤ coefficientRgMovingScale S.Cd.val S.cd.val β := by
  unfold coefficientRgMovingScale
  exact mul_nonneg S.Cd.property.le (Real.exp_nonneg _)

/-- The family pressure and the selected Markov rate give the positive tree weight and
nonnegative exponential rate used by the exceptional pin estimate. -/
theorem s8ExceptionalSelectedPressureRates
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x}) :
    0 < pressure.val / 32 ∧
      0 ≤ 8 * Real.sqrt 3 * S.H.val * S.κ.val := by
  constructor
  · exact div_pos pressure.property (by norm_num)
  · exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (8 : ℝ)) (Real.sqrt_nonneg 3))
        S.H.property.le) S.κ.property.le

/-- The stencil error choice `(η/4)^2` supplies both real sign conditions required by the
tagged pin theorem. -/
theorem s8ExceptionalStencilNumerics (η : ℝ) (hη : 0 < η) :
    let A₀ := (η / 4)^2
    0 ≤ A₀ ∧ Real.sqrt A₀ ≤ η / 4 := by
  dsimp only
  constructor
  · positivity
  · rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ η / 4)]

/-- The scale reserve follows from a finite carrier budget by choosing the profile constant
`KExc = 2*Bw/A`; when `t ≤ A`, the remaining degree ratio is at least one. -/
theorem s8ExceptionalScaleReserve_of_carrierBudget
    {A t Bw : ℝ} (hA : 0 < A) (ht : 0 < t) (hAt : t ≤ A)
    (hBw : 0 ≤ Bw) :
    let KExc := 2 * Bw / A
    0 ≤ KExc ∧ 2 * Bw ≤ A * KExc * (A / t)^2 := by
  dsimp only
  constructor
  · positivity
  · have hratio : 1 ≤ A / t := (le_div_iff₀ ht).2 (by simpa using hAt)
    have hpow : 1 ≤ (A / t)^2 := by nlinarith [sq_nonneg (A / t - 1)]
    have hmul : 0 ≤ A * (2 * Bw / A) := by positivity
    have hEq : A * (2 * Bw / A) = 2 * Bw := by
      field_simp [hA.ne']
    calc
      2 * Bw = (A * (2 * Bw / A)) * 1 := by rw [hEq]; ring
      _ ≤ (A * (2 * Bw / A)) * (A / t)^2 :=
        mul_le_mul_of_nonneg_left hpow hmul
      _ = A * (2 * Bw / A) * (A / t)^2 := rfl

/-- The selected line cap and the moving-scale decay give the denominator margin eventually.
This is the same half-margin used by the all-input pin normalization. -/
theorem s8ExceptionalDenominatorReserve_eventually
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) {Gline v : ℝ}
    (hGline : 0 ≤ Gline) (hv : 0 < v) :
    ∀ᶠ β : ℝ in atTop,
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        1 - 4 * (ENNReal.ofReal Gline *
          ENNReal.ofReal (coefficientRgMovingScale S.Cd.val S.cd.val β) /
          ENNReal.ofReal v) := by
  have hReserve := uvPrincipal_rootedActivity_denominator_eventually
    (Cd := S.Cd.val) (cd := S.cd.val) (v := v) (L := Gline) (C := 1)
    S.cd.property hv hGline
  filter_upwards [hReserve] with β hβ
  have hδ : ENNReal.ofReal (coefficientRgMovingScale S.Cd.val S.cd.val β) ≤
      ENNReal.ofReal (1 * coefficientRgMovingScale S.Cd.val S.cd.val β) := by
    rw [one_mul]
  have hh : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hhalf₀ := hβ (ENNReal.ofReal Gline)
    (ENNReal.ofReal (coefficientRgMovingScale S.Cd.val S.cd.val β)) le_rfl hδ
  have hhalf : 4 * (ENNReal.ofReal Gline *
      ENNReal.ofReal (coefficientRgMovingScale S.Cd.val S.cd.val β) /
      ENNReal.ofReal v) ≤ ENNReal.ofReal (1 / 2 : ℝ) :=
    hh.symm ▸ hhalf₀
  have hden : ENNReal.ofReal (1 / 2 : ℝ) ≤
      1 - 4 * (ENNReal.ofReal Gline *
        ENNReal.ofReal (coefficientRgMovingScale S.Cd.val S.cd.val β) /
        ENNReal.ofReal v) := by
    have h := tsub_le_tsub_left hhalf (1 : ℝ≥0∞)
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub (1 : ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
    simpa only [ENNReal.ofReal_one] using h
  exact hden

/-- The weighted-leg cap is definitionally the pinned carrier cap in the exceptional input.
This adapter keeps the emission distance and the `+1` root offset unchanged. -/
theorem s8ExceptionalCarrierCap_of_weightedLeg
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β) {scale a Bw : ℝ}
    (hLeg :
      (∑' x : QuotientHexVertex (rgPeriodLattice d.T.basis),
        PhysicalT3Successor.uvWeightedLeg d.G d.frame (P.O d.i d.y) d.nativeIx
          (P.cut d.i) d.receivingRadius a (scale / 2) 1
          (fun x => uvSectionOwnerDist d.T 0 x.1) x) ≤ ENNReal.ofReal Bw) :
      (∑' x : QuotientHexVertex (rgPeriodLattice d.T.basis),
        ENNReal.ofReal (uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx
          (P.cut d.i) d.receivingRadius x) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            ((scale / 2) * (uvSectionOwnerDist d.T 0 x.1 + 1))))) ≤
        ENNReal.ofReal Bw := by
  simpa only [PhysicalT3Successor.uvWeightedLeg] using hLeg

end TiltedIsing.Impl.RG.Packet3
