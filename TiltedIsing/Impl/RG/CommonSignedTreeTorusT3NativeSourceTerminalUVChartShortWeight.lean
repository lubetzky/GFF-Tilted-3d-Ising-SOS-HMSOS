-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePin
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitSelectedLineWeight
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSpan
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPrimitive
import Mathlib.Tactic

/-! # Spatial and degree charges of the short UV covariance comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- Charge the short comparison's source-to-emitter diameter to the
original endpoint supports and selected lines. The short scalar mark
pays the finite-size gain. The doubled slot price stays at the actual
external degree, with its receiving area factor intact. -/
theorem physicalT3_uvSmoothChart_shortWeight_le
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} {m : ℕ}
    (word : Fin (m+1) → E) (i : PhysicalT3UVChartFibre T word)
    {κ s t M : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hM : 0 ≤ M) :
    let Γ := torusFirstStepModePeriodLattice T
    let h : UVNativeTupleHistory i.2.2.1.val := i.2.2.2
    let mode := torusFirstStepModeQuotientEquiv T
    let src j := mode (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (word j).val)).1.val.1
    let emit j := mode (h.emitter j).2.1
    Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim src emit))) *
        M * t^h.degree / s^2 ≤
      ((∏ v, Real.exp (2 * κ * Real.sqrt s * (torusFirstTreesInputSupport (i.2.2.1.val v)).card)) *
        UVNativeTupleHistory.selectedReserve (κ * Real.sqrt s) h) * M * t^h.degree / s^2 := by
  intro Γ h mode src emit
  have hWeight := UVNativeTupleHistory.sourcedDiameterWeight_le word i.2.1 i.2.2.1.property h hκ hs
  have hReserve : 0 ≤ UVNativeTupleHistory.selectedReserve (κ * Real.sqrt s) h := by
    unfold UVNativeTupleHistory.selectedReserve physicalFieldCoordinateLineWeight
    exact Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hDiameter := hWeight.trans (mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
      (fun v _ => physicalT3_uvPrimitiveDiameterWeight_le_card (i.2.2.1.val v) hκ hs)) hReserve)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDiameter hM) (pow_nonneg ht _))
    (sq_nonneg s)

end TiltedIsing.Impl.RG.Packet3
