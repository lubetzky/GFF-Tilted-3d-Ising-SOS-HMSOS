-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularIndex

/-! # Short lift with the outgoing assignments left arbitrary -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- The exterior assignment affects the receiving word but leaves the
shortest lift and its full tree length unchanged. In particular the
unassigned chart fibre uses the same short test as the scalar estimate
on a coordinate history. -/
theorem physicalT3_uvSmoothChart_shortestLift_assign
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {m n : ℕ}
    (word : Fin (m+1) → E) (i : PhysicalT3UVChartFibre T word)
    (hi : VacuumRegularInputs D i.2.2.1.val) (out : Fin i.2.2.2.degree → Fin (2*n)) :
    let a := physicalT3_uvSmoothChartRegularHistory D word i hi
    let p : VacuumRegularTorusAllocatedTuple D T word i.2.1 :=
      ⟨i.2.2.1.val, hi, i.2.2.1.property⟩
    let b : PhysicalFieldRegularAllocatedHistory D T word i.1 n := ⟨i.2.1,p,(i.2.2.2.assign out).2⟩
    a.shortestLift hT = b.shortestLift hT ∧
      a.treeLength hT (a.shortestLift hT) = b.treeLength hT (b.shortestLift hT) := by
  intro a p b
  exact ⟨rfl, rfl⟩

end TiltedIsing.Impl.RG.Packet3
