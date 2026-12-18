-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSeriesLengthReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSeriesReadout

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- Absolute chart mass at the word's lifted anchors with primitive-size and tree-length weights. -/
@[expose] noncomputable def physicalFieldBarePlanarSmoothLengthBound
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {n : ℕ} (e : Fin (n+1) → CoefficientRgEdge) (κ ρ s σ τ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (B : ℝ) : Prop :=
    let I := Σ (k : ℕ) (owner : Fin (n+1) → Fin (k+1))
      (u : VacuumPlanarTuple T e owner), {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let row (j : I) : ℝ :=
      let u := j.2.2.1
      let h := j.2.2.2
      let src (l : Fin (n+1)) : (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T :=
        torusFirstStepModeCoordinates (vacuumLiftedSourceEdge T e u.val.2 l).1
      ((∏ v, Real.exp (σ * (u.val.1 v).edges.card)) * Real.exp (τ * Real.sqrt (s * h.val.length))) *
        ‖physicalFieldBarePlanarSmoothChart D β ξ w G S O e j.2.1 u h.val
          (Nat.sub_add_cancel h.property) src κ ρ s hρ hs‖
    Summable row ∧ (∑' j, row j) ≤ B

end TiltedIsing.Impl.RG.Packet3
