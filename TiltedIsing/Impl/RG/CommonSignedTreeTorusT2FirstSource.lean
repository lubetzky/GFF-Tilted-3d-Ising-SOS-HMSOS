-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Source
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAbsorbedReadout

/-! # First-shell physical source coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Weak51
open scoped Topology

/-- The first outgoing ordered coefficient is computed after adding the
finite endpoint and shell defect, on the physical retained projection.
The incoming field ratio at this step is zero in the history. -/
theorem physicalT2_firstOrderedCoordinate_of_uvVacuum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (R : PosWord → Raw) {E : Finset CoefficientRgEdge}
    (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (hZ : ∀ᶠ X in 𝓝 0, GrassmannEven (Z X) ∧ grassmannScalarPart G.modes (Z X) ≠ 0)
    {m : ℕ} (word : Fin m → E) (I : Finset (Fin (2*G.modes))) :
    let C := physicalKernelChart A false
    let F := physicalKernelGrid G A
    let v := jetFlowLocalEncode (V.localReadout (infraredScale C.shell 0))
    let u := PhysicalT2BulkHistory.state A V 0
    let U := C.sourceInput u R (fun _ _ _ => 0)
    let B X := F.bulk 1 (PhysicalT2BulkHistory.raw A V 0) +
      F.sourceValue m 1 E X (orderedField (C.pair u.1) U)
    let P := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 1)
    let aug := grassmannScalarPart G.modes
    let incoming X := finiteVolumeConnectedInteraction ((aug (Z X))⁻¹ • Z X)
    let δ X := F.defects C m V (fun _ => v) R (fun _ _ _ _ => 0) X (incoming X) 1
    let M X := physicalTorusFirstShellMoment G A v (Z X)
    coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I
      (P (B X + δ X))) word =
    coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I
      (finiteVolumeConnectedInteraction ((aug (M X))⁻¹ • M X))) word
    := by
  intro C F v u U B P aug incoming δ M
  have h : (fun X => (monomialBasis G.modes).coord I (P (B X + δ X))) =ᶠ[𝓝 0]
      fun X => (monomialBasis G.modes).coord I
        (finiteVolumeConnectedInteraction ((aug (M X))⁻¹ • M X)) := by
    filter_upwards [hZ] with X hX
    apply congrArg ((monomialBasis G.modes).coord I)
    exact (physicalTorusRegularShell_of_uvVacuum G A V (fun _ => v)
      R (fun _ _ _ _ => 0) X (Z X) hX.1 hX.2 m).1
  unfold coefficientRgSourceTaylorReadout
  rw [(h.iteratedFDeriv ℂ m).eq_of_nhds]

end TiltedIsing.Impl.RG.Packet3
