-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedSeedCharts
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWindingStatement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedWindingRadius
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartAlternatingSeed

/-! # The signed winding price on a smaller stopped disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The two literal half-carried and alternated UV charts retain the
winding exponential when the source radius and price shrink together. -/
theorem physicalT3_uvSmoothAlternatingRestartCharts_sub_le_of_shrunkDisc
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {κ ρ c C B θ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hC : 0 < C) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWind : physicalT3_uvSmoothAlternatingWindingAt D β ξ hT G S O cut r o E
      κ ρ O.shell.dStar.val c C B hκ hρ O.shell.dStar.property)
    (hX : ‖X‖ ≤ θ * (1 / (2 * ((E.card : ℝ) + 1) * C))) :
    let seeds := physicalT3_uvSmoothAlternatingRestartCharts D β ξ hT G S O cut r o X κ ρ hκ hρ
    let s := O.shell.dStar.val
    let price := B * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (fun e : E => torusFirstStepModeCoordinates e.val.1)))
    ‖seeds.1 - seeds.2‖ ≤ θ * (price * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * (s / 2)))) := by
  intro seeds s price
  let Γ := torusFirstStepModePeriodLattice T
  let e := (fun e : E => torusFirstStepModeQuotientEquiv T
    (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
  let carry := sourcedJetHalfCarry Γ e 2 κ ρ s hκ hρ O.shell.dStar.property
  let alt := sourcedJetChartAlternatingCLM Γ e κ ρ (s / 2) hρ (half_pos O.shell.dStar.property)
  let L := alt.comp carry
  have hR : 0 ≤ 1 / (2 * ((E.card : ℝ) + 1) * C) :=
    div_nonneg zero_le_one (mul_nonneg (by positivity) hC.le)
  obtain ⟨ht, hp, hcomp⟩ := hWind
  have hRead (v : SourcedJetChart Γ) :
      L v = sourcedJetChartAlternating Γ e 2 κ ρ (s / 2) hρ
        (half_pos O.shell.dStar.property) (carry v) := rfl
  have hScale : infraredScale (physicalNativeShellChart (movingNativeChart O)).shell 0 = s / 2 := by
    simp only [infraredScale, pow_zero, div_one]
    rfl
  have h := physicalT3_rootedSource_winding_shrink_of_disc hR hθ hθ₁ _ _ L ht hp hcomp X hX
  simpa only [hRead, seeds, physicalT3_uvSmoothAlternatingRestartCharts, hScale, Γ, e, s, carry, price]
    using h

end TiltedIsing.Impl.RG.Packet3
