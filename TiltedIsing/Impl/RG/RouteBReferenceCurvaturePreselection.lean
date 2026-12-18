-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBItem5PreselectionFloor
import TiltedIsing.Impl.RG.RouteBCurvatureScaleCap
import TiltedIsing.Impl.RG.RouteBProjectedDifferenceBudget
import TiltedIsing.Impl.RG.RouteBProjectedHistoryOn

/-! # Reference shell controls at the preselection prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The curvature witness supplies the reference shell bounds at the prices
fixed before selection. -/
theorem packet8RouteB_referenceShells_at_preselectionPrices
    (sp u q i g : P188.Pos)
    {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W sp.val s b)
    (hs : s.val ≤ (routeB_curvatureShells_on_compactNativeCharts sp.val sp.property).choose_spec.choose)
    (w : W.weights) (y : DressedSourceParameter s.val b) :
    let h := routeB_curvatureShells_on_compactNativeCharts sp.val sp.property
    let S := h.choose_spec
    let prices := packet8RouteBItem5PricesAt sp u q i g
    ∀ j z, ‖z‖ ≤ h.choose →
      SourceRGShellBounds (physicalNativeShellChart (movingNativeChart (P.O w y))) j
        prices.2.2.val (prices.1.val / 2) (prices.2.1.val / 2)
        (criticalComplexShells (physicalNativeShellChart (movingNativeChart (P.O w y)))
          (fun _ => z) true j) := by
  intro h S prices j z hz
  let r := S.choose_spec
  let l := r.choose_spec
  let m := l.choose_spec
  let t := m.choose_spec
  let p := t.choose_spec
  have hbase := (p.2.2.2.2.2.2 P hs w y).1 j z hz
  have hrate : prices.2.2.val ≤ r.choose := by
    dsimp [prices, packet8RouteBItem5PricesAt, h, S, r]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hline : l.choose ≤ prices.1.val / 2 := by
    dsimp [prices, packet8RouteBItem5PricesAt, h, S, r, l]
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      (le_max_right i.val l.choose)
  have hgram : m.choose ≤ prices.2.1.val / 2 := by
    dsimp [prices, packet8RouteBItem5PricesAt, h, S, r, l, m]
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      ((le_max_left m.choose t.choose).trans (le_max_right g.val (max m.choose t.choose)))
  obtain ⟨⟨hSupport, ⟨G⟩⟩, hSmooth⟩ :=
    sourceRGShellBounds_kappa_mono hbase prices.2.2.property.le hrate
  exact ⟨⟨hSupport, ⟨G.monoConst hline hgram⟩⟩, hSmooth⟩

end TiltedIsing.Impl.RG.Weak51
