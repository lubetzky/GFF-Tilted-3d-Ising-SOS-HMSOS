-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarHistoryIndex

/-! # Regular histories of the smooth UV chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- Supply the constant outgoing assignment to the actual regular
smooth chart history. This selects the relative lift fibre without
changing any original slot in the contraction. -/
@[expose] noncomputable def physicalT3_uvSmoothChartRegularHistory
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    (i : PhysicalT3UVChartFibre T w) (hi : VacuumRegularInputs D i.2.2.1.val) :
    PhysicalFieldRegularAllocatedHistory D T w i.1 1 :=
  let q := i.2.2.1
  let P : VacuumRegularTorusAllocatedTuple D T w i.2.1 := ⟨q.val, hi, q.property⟩
  let h := i.2.2.2.assign (n := 1) (fun _ => 0)
  ⟨i.2.1, P, h.2⟩

end TiltedIsing.Impl.RG.Packet3
