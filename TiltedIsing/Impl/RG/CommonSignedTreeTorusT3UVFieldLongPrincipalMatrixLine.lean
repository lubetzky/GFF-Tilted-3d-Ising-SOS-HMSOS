-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMatrixReceiver
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPhysicalWindow
import Mathlib.Tactic

/-! # Selected-line cap on the matrix-inverse principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51 Filter PhysicalT3Successor
open scoped Classical ENNReal

/-- Changing the receiving inverse leaves the finite principal covariance equal
on every section window. -/
theorem uvSectionS8PrincipalMatrixData_covariance_eq_finiteData
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support b β : ℝ}
    {s : {x : ℝ // 0 < x}} {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β) (t : ℕ × Finset HexVertex) :
    (uvSectionS8PrincipalMatrixData d t).1 = (uvSectionS8PrincipalFiniteData d t).1 :=
  rfl

/-- The half-margin in the section inverse supplies a selected-line cap
independent of the member coordinate and torus. -/
theorem uvSectionS8PrincipalMatrix_selectedLine_eventually_of_halfMargin
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support b β : ℝ}
    {s : {x : ℝ // 0 < x}} {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (ha : 0 ≤ a) (hCi : 0 ≤ Ci)
    (hrate : 2 * (a * Real.sqrt (s.val / 2)) ≤
      κ * Real.sqrt (sourceFastSetup (P.fast d.i) d.y).s0.val)
    (hExt : a * Real.sqrt (s.val / 2) ≤ P.C.externalExponent)
    (hRow : a * Real.sqrt (s.val / 2) ≤ P.C.rowExponent)
    (hsmall : 6 * Fintype.card JetLeg * Ci *
      ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2)
    (hscale : s.val ≤ (sourceFastSetup (P.fast d.i) d.y).s0.val) :
    ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
      ∀ x, (∑' y, ENNReal.ofReal (4 * Real.exp 4) *
        (2 * vacuumTorusSelectedSupportLine d.T (a * Real.sqrt (s.val / 2))
          (uvSectionS8PrincipalMatrixData d t).1 x y)) ≤
        ENNReal.ofReal (4 * Real.exp 4) *
          (2 * ENNReal.ofReal (4 * (P.C.rowMass +
            (Fintype.card JetLeg : ℝ)^3 * P.C.externalMass^2 * (Ci / s.val) * 2))) := by
  let S₀ := sourceFastSetup (P.fast d.i) d.y
  let p : ℝ := Fintype.card JetLeg
  let u := Real.sqrt P.C.scale
  have hu : 0 < u := Real.sqrt_pos.2 P.C.scale_pos
  have hden : (1/2 : ℝ) ≤ 1 - 6 * p * Ci * ‖S₀.y‖ := by dsimp [p, S₀]; linarith
  have hInv : (1 - 6 * p * Ci * ‖S₀.y‖)⁻¹ ≤ 2 := by
    calc
      _ ≤ (1/2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
      _ = 2 := by norm_num
  have hdiv : Ci / S₀.s0.val ≤ Ci / s.val :=
    div_le_div_of_nonneg_left hCi s.property hscale
  have hcancel :
      (p * (u * P.C.externalMass)) * (p * (Ci / S₀.s0.val)) *
        (p * (u⁻¹ * P.C.externalMass)) =
        p^3 * P.C.externalMass^2 * (Ci / S₀.s0.val) := by
    field_simp [hu.ne']
    <;> ring
  have hprice :
      (p * (u * P.C.externalMass)) * (p * (Ci / S₀.s0.val)) *
        (p * (u⁻¹ * P.C.externalMass)) * (1 - 6 * p * Ci * ‖S₀.y‖)⁻¹ ≤
        p^3 * P.C.externalMass^2 * (Ci / s.val) * 2 := by
    rw [hcancel]
    have hp : 0 ≤ p := Nat.cast_nonneg _
    have hmass : 0 ≤ p^3 * P.C.externalMass^2 := mul_nonneg (pow_nonneg hp _) (sq_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv hmass) hInv
      (inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1/2).trans hden))
      (mul_nonneg hmass (div_nonneg hCi s.property.le))
  have hLine := uvSectionS8PrincipalFiniteData_selectedLine_eventually_of_rate d H
    (mul_nonneg ha (Real.sqrt_nonneg _)) hrate hExt hRow (lt_of_le_of_lt hsmall (by norm_num))
  filter_upwards [hLine] with t ht
  intro x
  rw [uvSectionS8PrincipalMatrixData_covariance_eq_finiteData, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left]
  apply mul_le_mul' le_rfl (mul_le_mul' le_rfl ((ht x).trans (ENNReal.ofReal_le_ofReal ?_)))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hprice) (by norm_num)

end TiltedIsing.Impl.RG.Packet3
