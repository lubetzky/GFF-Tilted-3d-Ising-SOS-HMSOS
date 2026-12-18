-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedPlanarHistory

/-! # Inverse length readback on the signed fixed-tuple equivalence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- Read the bound on the lift of a given planar history using the
inverse of the signed history map. -/
theorem physicalFieldRegularPlaneFastHistory_symm_length_of_signedSlots
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (u : {u : VacuumPlanarTuple T (Subtype.val ∘ word) owner // VacuumPlanarTupleRegular D u}) :
    let p := vacuumRegularPlanarTupleProject D T hT word owner u
    let signed := physicalFieldRegularPlaneFastHistory_equiv_of_signedSlots D hT word owner u
    let G := signed.choose_spec.choose
    let A (h : UVNativeTupleHistory p.val) : PhysicalFieldRegularAllocatedHistory D T word k 1 :=
      ⟨owner,p,(h.assign (n := 1) (fun _ => 0)).2⟩
    ∀ g : UVPlaneFastTupleHistory u.val.val.1,
      let a := A (G.symm g)
      a.treeLength hT ((a.planarLiftEquiv hT).symm ⟨u,rfl⟩) ≤
        (∑ v, 2 * ((u.val.val.1 v).edges.card : ℝ)) + g.selectedLength := by
  intro p signed G A g a
  have hLen := signed.choose_spec.choose_spec.2.2.2 (G.symm g)
  change a.treeLength hT ((a.planarLiftEquiv hT).symm ⟨u,rfl⟩) ≤
    (∑ v, 2 * ((u.val.val.1 v).edges.card : ℝ)) + (G (G.symm g)).selectedLength at hLen
  exact hLen.trans_eq (congrArg (fun z => (∑ v, 2 * ((u.val.val.1 v).edges.card : ℝ)) +
    UVPlaneFastTupleHistory.selectedLength z) (G.apply_symm_apply g))

end TiltedIsing.Impl.RG.Packet3
