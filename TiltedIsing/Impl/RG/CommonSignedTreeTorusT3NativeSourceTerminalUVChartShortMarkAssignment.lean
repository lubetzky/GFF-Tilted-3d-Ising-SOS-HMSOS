-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortAssignment
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularScalar

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The covariance mark retains its value at the shortest lift when the
outgoing assignment is replaced by a grid assignment. -/
theorem physicalT3_uvSmoothChart_shortMark_assign
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    (i : PhysicalT3UVChartFibre T w) (hi : VacuumRegularInputs D i.2.2.1.val)
    (out : Fin i.2.2.2.degree → Fin (2 * G.modes)) (sign : ℂ) :
    let a := physicalT3_uvSmoothChartRegularHistory D w i hi
    let p : VacuumRegularTorusAllocatedTuple D T w i.2.1 :=
      ⟨i.2.2.1.val, hi, i.2.2.1.property⟩
    let b : PhysicalFieldRegularAllocatedHistory D T w i.1 G.modes :=
      ⟨i.2.1,p,(i.2.2.2.assign out).2⟩
    (∑' c, ‖physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r 0 sign a
      (a.shortestLift hT) c‖) =
    ∑' c, ‖physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r 0 sign b
      (b.shortestLift hT) c‖ := by
  intro a p b
  rfl

end TiltedIsing.Impl.RG.Packet3
