-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTuplePin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarWave

import all TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates

/-! # The signed factor before assigning the lifted planar emitters -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- The original labelled planar endpoints and Wick signs, with both
Taylor factorials and the native fast covariance on the lifted slots. -/
@[expose] noncomputable def physicalFieldBarePlanarBBFFactor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {r m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1) : ℂ :=
  let words := vacuumBarePlanarWords u.val.1
  let label := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum role h.1.property)
  let x i := torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role h.1.property i)).1
  let y j := torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role h.1.property j)).1
  let fast := physicalVacuumNativeLatticeRow S.family S.member O 0
  let C : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => fast (x i-y j)
  let marks := vacuumLiftedSourceEdge T e u.val.2
  let amp i := vacuumPlanarAllocatedAmplitude D β ξ w (u.val.1 i)
    (sourceAllocatedDirections owner marks i)
  let sign := ((m+1).factorial : ℂ)⁻¹ * ((r+1).factorial : ℂ)⁻¹ * f.wickSign *
    (contractionHistorySign h.2.2.val : ℂ)
  outerBBFProduct h.2.1.val f.blackVertex f.whiteVertex h.2.2.val sign amp C

/-- The modulus of the bare signed factor is the actual fast-history
mass at degree radius one times the allocated endpoint moduli. -/
theorem physicalFieldBarePlanarBBFFactor_enorm
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {r m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1) :
    let marks := vacuumLiftedSourceEdge T e u.val.2
    let amp i := vacuumPlanarAllocatedAmplitude D β ξ w (u.val.1 i)
      (sourceAllocatedDirections owner marks i)
    let fast := physicalVacuumNativeLatticeRow S.family S.member O 0
    ‖physicalFieldBarePlanarBBFFactor D β ξ w G S O e owner u h‖ₑ =
      ((m+1).factorial : ℝ≥0∞)⁻¹ * ((r+1).factorial : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (∏ i, ‖amp i‖) * h.mass fast fast 1 := by
  intro marks amp fast
  let label := firstTreeInputSlotLabel (vacuumBarePlanarWords u.val.1)
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (vacuumBarePlanarWords u.val.1))
    (firstTreeBalancedRoleEnum role h.1.property)
  have hwick : ‖f.wickSign‖ = 1 := by
    obtain ⟨j, hj⟩ := f.wickSign_is_unit_sign
    rw [hj]
    exact firstTree_unitSign_norm j
  have hhist : ‖(contractionHistorySign h.2.2.val : ℂ)‖ = 1 := by
    exact firstTree_unitSign_norm _
  let C : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j =>
    fast (torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role h.1.property i)).1 -
      torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role h.1.property j)).1)
  let lin := contractionCovarianceProduct C h.2.2.val
  let res := outerResidualIntegral h.2.1.val f.blackVertex f.whiteVertex h.2.2.val C
  let p := (m+1).factorial
  let q := (r+1).factorial
  let sign := (p : ℂ)⁻¹ * (q : ℂ)⁻¹ * f.wickSign *
    (contractionHistorySign h.2.2.val : ℂ)
  have hmass : h.mass fast fast 1 = ENNReal.ofReal (‖lin‖ * ‖res‖) := by
    change ENNReal.ofReal ((1 : ℝ) ^ h.degree) * ENNReal.ofReal (‖lin‖ * ‖res‖) = _
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
  change ‖sign * (∏ i, amp i) * lin * res‖ₑ =
    (p : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∏ i, ‖amp i‖) * h.mass fast fast 1
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn : ‖sign‖ = (p : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
    simp only [sign, norm_mul, norm_inv, Complex.norm_natCast, hwick, hhist, mul_one]
  rw [← ofReal_norm, show ‖sign * (∏ i, amp i) * lin * res‖ =
    ‖sign‖ * (∏ i, ‖amp i‖) * (‖lin‖ * ‖res‖) by
      rw [norm_mul, norm_mul, norm_mul, norm_prod, mul_assoc (_ * _)],
    hn, hmass, ENNReal.ofReal_mul (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (p : ℝ)⁻¹ * (q : ℝ)⁻¹),
    ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), ENNReal.ofReal_inv_of_pos hp,
    ENNReal.ofReal_inv_of_pos hq, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Collect the hard-mask planar Fourier assignments at one bare
history. Its original signed factor multiplies the wedge at the
original lifted sites. -/
theorem physicalFieldBarePlanar_sum_assignments_eq_word
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {r m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (I : Finset (Fin (2*G.modes))) :
    let assign (a : Fin h.degree → Fin (2*G.modes)) :
        PhysicalFieldBarePlanarHistory u.val.1 G.modes := ⟨h.1,h.2.1,h.2.2,a⟩
    let wave i := physicalFieldBarePlanarRetainedWave G S O 0 (h.emitter i).2
    (∑ a, physicalFieldBarePlanarCutoffRow D β ξ w G S O e owner u (assign a) 0 I) =
      physicalFieldBarePlanarBBFFactor D β ξ w G S O e owner u h *
        (monomialBasis G.modes).coord I (ExteriorAlgebra.ιMulti ℂ h.degree wave) := by
  intro assign wave
  rw [externalCoordinate_eq_sum_labels, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [physicalFieldBarePlanarCutoffRow, physicalFieldBarePlanarBBFFactor,
    torusFirstStepBBFCoordinateEntry, torusFirstStepBBFCoordinateSummand, outerBBFProduct,
    outerResidualIntegral, Function.id_comp, Function.comp_apply, assign, wave,
    UVPlaneFastTupleHistory.emitter]
  ac_rfl

end TiltedIsing.Impl.RG.Packet3
