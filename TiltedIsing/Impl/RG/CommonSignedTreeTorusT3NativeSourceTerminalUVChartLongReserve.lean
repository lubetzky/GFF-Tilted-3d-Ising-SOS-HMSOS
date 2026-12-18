-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSpan
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPrimitive
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitLongTorusReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeLongRooted
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePin
import Mathlib.Tactic

/-! # Spatial reserve for long regular histories of the smooth UV chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

private theorem selectedReserve_add {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    {k : ℕ} {P : Fin (k+1) → TorusFirstTreesInput T J}
    (h : UVNativeTupleHistory P) (α γ : ℝ) :
    h.selectedReserve (α + γ) = h.selectedReserve α * h.selectedReserve γ := by
  unfold UVNativeTupleHistory.selectedReserve physicalFieldCoordinateLineWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  simp only [firstIntegrationSpatialWeight, add_mul, Real.exp_add]

/-- A long regular history of the smooth chart pays the winding gain by
increasing the endpoint size charge and selected-line rate on that same
history. The source and emitter diameter keeps its original rate. -/
theorem physicalT3_uvSmoothChart_longSpatial_le
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {m : ℕ}
    (e : Fin (m+1) → E) (i : PhysicalT3UVChartFibre T e)
    (hi : VacuumRegularInputs D i.2.2.1.val)
    {κ s H c : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hH : D.shapeConstant ≤ H) (hc : 0 ≤ c) :
    let a := physicalT3_uvSmoothChartRegularHistory D e i hi
    let u := a.shortestLift hT
    let P := i.2.2.1.val
    let h := i.2.2.2
    let mode := torusFirstStepModeQuotientEquiv T
    let src j := mode (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val)).1.val.1
    let emit j := mode (h.emitter j).2.1
    vacuumTreeSystole T / 4 ≤ a.treeLength hT u →
    Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src emit))) ≤
      Real.exp (-c * (Real.sqrt (1 / (24 * H)) * Real.sqrt ((T.scale : ℝ) * s))) *
        ((∏ v, Real.exp (2 * κ * Real.sqrt s * (torusFirstTreesInputSupport (P v)).card +
          2 * c * vacuumTorusInputSize (P v))) * h.selectedReserve ((κ+c) * Real.sqrt s)) := by
  intro a u P h mode src emit hLong
  let gain := Real.exp (-c * (Real.sqrt (1 / (24 * H)) * Real.sqrt ((T.scale : ℝ) * s)))
  let A := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src emit)))
  let R v := Real.exp (2 * κ * Real.sqrt s * (torusFirstTreesInputSupport (P v)).card)
  let W v := Real.exp (2 * c * vacuumTorusInputSize (P v))
  have ha : A ≤ (∏ v, R v) * h.selectedReserve (κ * Real.sqrt s) := by
    refine (h.sourcedDiameterWeight_le e i.2.1 i.2.2.1.property hκ hs).trans ?_
    apply mul_le_mul_of_nonneg_right _ (UVNativeTupleHistory.selectedReserve_nonneg _ h)
    exact Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
      (fun v _ => physicalT3_uvPrimitiveDiameterWeight_le_card (P v) hκ hs)
  have hw : Real.exp (c * a.treeReserve hT u s) ≤ (∏ v, W v) * h.selectedReserve (c * Real.sqrt s) := by
    let ref := vacuumRegularLiftReference D T hT e a.1 a.2.1
    have hsize (v : Fin (i.1+1)) :
        ((ref.endpoint v).edges.card : ℝ) = vacuumTorusInputSize (P v) :=
      vacuumTorusInputSize_of_project (P v) (ref.endpoint v) (ref.embedded v) (ref.projects v)
    have hBound := a.treeReserve_exp_le_torusLineWeight hT hs hs₁ hc
    change Real.exp (c * a.treeReserve hT u s) ≤
      (∏ v, Real.exp (2*c*(ref.endpoint v).edges.card)) * h.selectedReserve (c * Real.sqrt s) at hBound
    simpa only [hsize, W] using hBound
  have hpay : 1 ≤ gain * Real.exp (c * a.treeReserve hT u s) := by
    dsimp only [gain]
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left (a.longTree_sqrt_le hT u hs hH hLong) hc])
  change A ≤ gain * _
  calc
    A ≤ (gain * Real.exp (c * a.treeReserve hT u s)) * A :=
      le_mul_of_one_le_left (Real.exp_nonneg _) hpay
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      refine (mul_le_mul hw ha (Real.exp_nonneg _)
        (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
          (UVNativeTupleHistory.selectedReserve_nonneg _ h))).trans_eq ?_
      rw [add_mul, selectedReserve_add]
      calc
        _ = ((∏ v, R v) * (∏ v, W v)) *
            (h.selectedReserve (κ * Real.sqrt s) * h.selectedReserve (c * Real.sqrt s)) := by ring
        _ = _ := by simp only [← Finset.prod_mul_distrib, R, W, Real.exp_add]

end TiltedIsing.Impl.RG.Packet3
