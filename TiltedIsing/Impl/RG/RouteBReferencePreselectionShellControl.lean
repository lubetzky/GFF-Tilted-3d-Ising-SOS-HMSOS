-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCurvaturePreselection
public import TiltedIsing.Impl.RG.RouteBReferenceShellControlLowerRate

/-! # Reference shell control at preselection prices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow.TwoRun

/-- The selected preselection shell bound gives control at a smaller rate. -/
theorem routeB_referencePairControl_at_preselectionPrices
    (sp u q ip gp : P188.Pos)
    {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W sp.val s b)
    (hs : s.val ≤ (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose_spec.choose)
    (w : W.weights) (y : DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hκle : κ ≤ (packet8RouteBItem5PricesAt sp u q ip gp).2.2.val) :
    let A := movingNativeChart (P.O w y)
    let D := physicalNativeShellChart A
    ‖nativeStepRatio D g j‖ ≤
      (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose →
    Nonempty (JetKernelTreeShellControl
      ((physicalKernelChart A true).pair (routeBReferenceCovarianceHistory D g j))
      κ (infraredScale D.shell j)
      ((packet8RouteBItem5PricesAt sp u q ip gp).1.val / 2)
      ((packet8RouteBItem5PricesAt sp u q ip gp).2.1.val / 2)) := by
  intro A D hz
  have hbase := packet8RouteB_referenceShells_at_preselectionPrices sp u q ip gp
    P hs w y j (nativeStepRatio D g j) hz
  have heq : criticalComplexShells D (fun _ => nativeStepRatio D g j) true j =
      criticalComplexShells D (nativeStepRatio D g) true j :=
    routeB_referenceShell_eq_of_ratio_at D _ _ j rfl
  rw [heq] at hbase
  exact routeB_referencePairControl_of_nativeShellBounds_lowerRate A g j hκ hκle hbase

end TiltedIsing.Impl.RG.Packet3
