-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlaneFibreTransport

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The positive-degree regular planar fibre of the winding assembly
has the regularity restriction on the original tuple of each history. -/
@[expose] def physicalT3_uvRegularPlanePositive_regroup
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E) :
    let J := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    {i : J // VacuumPlanarTupleRegular D i.2.2.1} ≃
      Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : {u : VacuumPlanarTuple T (Subtype.val ∘ w) owner // VacuumPlanarTupleRegular D u}),
        {h : UVPlaneFastTupleHistory u.val.val.1 // 2 ≤ h.degree} := by
  intro J
  exact
    { toFun := fun ⟨⟨k, owner, u, h⟩, hu⟩ => ⟨k, owner, ⟨u, hu⟩, h⟩
      invFun := fun ⟨k, owner, ⟨u, hu⟩, h⟩ => ⟨⟨k, owner, u, h⟩, hu⟩
      left_inv := by rintro ⟨⟨k, owner, u, h⟩, hu⟩; rfl
      right_inv := by rintro ⟨k, owner, ⟨u, hu⟩, h⟩; rfl }

end TiltedIsing.Impl.RG.Packet3
