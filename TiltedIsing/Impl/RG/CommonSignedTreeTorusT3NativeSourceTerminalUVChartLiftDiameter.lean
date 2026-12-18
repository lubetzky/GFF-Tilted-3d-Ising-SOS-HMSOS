-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVEmitterLabel
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates

/-! # Source and emitter diameter on the actual short lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical

/-- The chosen planar lift gives the original native emitter in mode
coordinates, including the cast to the chart's emitted degree. -/
theorem physicalT3_uvSmoothChart_liftedEmitter_mode_eq
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m n : ℕ} (word : Fin (m+1) → E)
    (i : PhysicalT3UVChartFibre T word) (hi : VacuumRegularInputs D i.2.2.1.val)
    (hn : n+2 = i.2.2.2.degree) :
    let a := physicalT3_uvSmoothChartRegularHistory D word i hi
    let slots := firstTreeInputSlotLabel (physicalTorusOuterWords a.outer.1)
    let role := firstTreeChoiceRole (fun j => (slots j).2 != 0) a.outer.2.1.val
    let es := firstTreeRoleExternalSlot role a.outer.2.1.property
    ∀ (u : a.Lifts hT) j,
      (torusFirstStepModeCoordinates (a.liftedSlot hT u (es (Fin.cast hn j))) :
        HexCoord ⧸ torusFirstStepModePeriodLattice T) =
      torusFirstStepModeQuotientEquiv T (i.2.2.2.emitter (Fin.cast hn j)).2.1 := by
  intro a slots role es u j
  rw [← torusFirstStepModeQuotientEquiv_mk]
  apply congrArg (torusFirstStepModeQuotientEquiv T)
  have hLift := (a.liftedSlot_spec hT u (es (Fin.cast hn j))).1
  have hEmit := congrArg Prod.fst (uvTupleEmitter_eq_label i.2.2.2 (Fin.cast hn j) (fun _ => 0))
  exact hLift.trans hEmit.symm

end TiltedIsing.Impl.RG.Packet3
