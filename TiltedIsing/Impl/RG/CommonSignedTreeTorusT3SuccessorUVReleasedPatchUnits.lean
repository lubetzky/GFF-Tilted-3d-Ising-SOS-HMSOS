-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSignedEmission
import Mathlib.Tactic

/-! # The quotient normalization of the two released patch legs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The two patch legs of a released black–white pair carry reciprocal
quotient and field factors. Their product keeps the orientation of each
image and the original mode gauge. The reciprocal volume factors cancel. -/
theorem physicalT3_outerSiteLine_blackWhite_mul_eq_gauge
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) {r : ℝ} (hr : r ≠ 0)
    (xb xw zb zw : HexCoord) (γb γw : Γ[T]) :
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun
      (2 * cut.cutoff.d.val) 0
    let leg (a b : HexCoord) (γ : Γ[T]) :=
      ((τ (R a))⁻¹ * τ (R b)) * (τ⁻¹ γ.val * f (R (a - b) + γ.val))
    physicalT3OuterSiteLine cut y r 1 xb zb γb * physicalT3OuterSiteLine cut y r 0 xw zw γw =
      torusFirstStepModeGauge y * (leg xb zb γb * leg zw xw γw) := by
  intro τ R f leg
  let B : ℂ := (r / Real.sqrt cut.cutoff.d.val : ℝ)
  let W : ℂ := (r * Real.sqrt cut.cutoff.d.val : ℝ)
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let V : ℂ := Fintype.card (HexCoord ⧸ Γ[T])
  let F := lastModeFourierNormalization T
  let g := torusFirstStepModeGauge y
  have hd := Real.sqrt_pos.mpr cut.cutoff.d.property
  have hB : B ≠ 0 := by
    change (((r / Real.sqrt cut.cutoff.d.val : ℝ) : ℂ)) ≠ 0
    exact_mod_cast div_ne_zero hr hd.ne'
  have hW : W ≠ 0 := by
    change (((r * Real.sqrt cut.cutoff.d.val : ℝ) : ℂ)) ≠ 0
    exact_mod_cast mul_ne_zero hr hd.ne'
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hVN : V = N := by
    change (Fintype.card (HexCoord ⧸ Γ[T]) : ℂ) =
      (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℂ)
    exact_mod_cast (Fintype.card_congr (torusFirstStepModeQuotientEquiv T)).symm
  have hF : F ≠ 0 := by
    have hp : (0 : ℝ) < Fintype.card (HexCoord ⧸ Γ[T]) := Nat.cast_pos.mpr Fintype.card_pos
    change (Real.sqrt (Fintype.card (HexCoord ⧸ Γ[T]) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  have hblack :
      physicalT3OuterSiteLine cut y r 1 xb zb γb = -(V * (F⁻¹ * (g * W⁻¹))) *
        (W * leg xb zb γb) := by
    simp only [physicalT3OuterSiteLine, physicalT3OuterOutgoingSiteUnit, physicalTorusOuterOutgoingImage,
      show (1 : Fin 2) ≠ 0 by decide, decide_false, Bool.false_eq_true, ite_false, ite_true,
      V, F, g, W, leg, τ, R, f]
  have hwhite :
      physicalT3OuterSiteLine cut y r 0 xw zw γw = (F * (N⁻¹ * B⁻¹)) *
        (-B * leg zw xw γw) := by
    simp only [physicalT3OuterSiteLine, physicalT3OuterOutgoingSiteUnit, physicalTorusOuterOutgoingImage,
      eq_self, decide_true, ite_true, F, N, B, leg, τ, R, f]
  rw [hblack, hwhite, hVN]
  change -(N * (F⁻¹ * (g * W⁻¹))) * (W * leg xb zb γb) *
      ((F * (N⁻¹ * B⁻¹)) * (-B * leg zw xw γw)) = g * (leg xb zb γb * leg zw xw γw)
  field_simp [hB, hW, hN, hF]

end TiltedIsing.Impl.RG.Packet3
