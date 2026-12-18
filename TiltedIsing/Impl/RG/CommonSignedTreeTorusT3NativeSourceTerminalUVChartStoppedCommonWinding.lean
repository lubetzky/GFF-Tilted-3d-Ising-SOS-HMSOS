-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWindingStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedSeedCharts
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedWindingDisc

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The UV part of a common forcing allowance controls the signed
restart difference on the same smaller source disc. -/
theorem physicalT3_uvRestart_winding_le_of_commonDiscPrice
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {κ ρ c C B θ M : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hC : 0 < C)
    (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWind : physicalT3_uvSmoothAlternatingWindingAt D β ξ hT G frame O cut r o E
      κ ρ O.shell.dStar.val c C B hκ hρ O.shell.dStar.property)
    (hX : ‖X‖ ≤ θ * (1 / (2 * ((E.card : ℝ) + 1) * C)))
    (hPrice : θ * (B * Real.exp (κ * Real.sqrt (O.shell.dStar.val * planarTupleDiameter
      (fun e : E => torusFirstStepModeCoordinates e.val.1)))) ≤ M) :
    let seeds := physicalT3_uvSmoothAlternatingRestartCharts D β ξ hT G frame O cut r o X κ ρ hκ hρ
    ‖seeds.1 - seeds.2‖ ≤ M * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * (O.shell.dStar.val / 2))) := by
  intro seeds
  have h := physicalT3_uvSmoothAlternatingRestartCharts_sub_le_of_shrunkDisc
    D β ξ hT G frame O cut r o X hκ hρ hC hθ hθ₁ hWind hX
  exact h.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hPrice (Real.exp_nonneg _))

end TiltedIsing.Impl.RG.Packet3
