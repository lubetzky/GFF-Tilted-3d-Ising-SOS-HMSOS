-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLiftedPlanarRow
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarHistoryIndex

/-! # The common regular fibre before Fourier assignment -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- Lift a chosen family of fixed-tuple fast-history equivalences to the
whole regular fibre at one connected order. The inverse restores the
original tuple's lift over the same source allocation and native history. -/
theorem physicalFieldRegularPlaneFastFibre_equiv_of_historyEquivs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E) :
    let Owner := Fin (m+1) → Fin (k+1)
    let P (owner : Owner) := VacuumRegularTorusAllocatedTuple D T word owner
    let U (owner : Owner) :=
      {u : VacuumPlanarTuple T (Subtype.val ∘ word) owner // VacuumPlanarTupleRegular D u}
    let project (owner : Owner) (u : U owner) := vacuumRegularPlanarTupleProject D T hT word owner u
    let a (owner : Owner) (p : P owner) (h : UVNativeTupleHistory p.val) :
        PhysicalFieldRegularAllocatedHistory D T word k 1 :=
      ⟨owner,p,(h.assign (n := 1) (fun _ => 0)).2⟩
    let I := Σ (owner : Owner) (p : P owner), UVNativeTupleHistory p.val
    let J := Σ (owner : Owner) (u : U owner), UVPlaneFastTupleHistory u.val.val.1
    ∀ (history : ∀ (owner : Owner) (u : U owner),
        UVNativeTupleHistory (project owner u).val ≃ UVPlaneFastTupleHistory u.val.val.1),
    ∃ e : (Σ j : I, (a j.1 j.2.1 j.2.2).Lifts hT) ≃ J,
      ∀ (owner : Owner) (u : U owner) (g : UVPlaneFastTupleHistory u.val.val.1),
        let h := (history owner u).symm g
        let b := a owner (project owner u) h
        e.symm ⟨owner,u,g⟩ = ⟨⟨owner,project owner u,h⟩,(b.planarLiftEquiv hT).symm ⟨u,rfl⟩⟩ := by
  intro Owner P U project a I J history
  let H (owner : Owner) (p : P owner) := UVNativeTupleHistory p.val
  let L (owner : Owner) (p : P owner) (h : H owner p) := (a owner p h).Lifts hT
  let lift (owner : Owner) (p : P owner) (h : H owner p) := (a owner p h).planarLiftEquiv hT
  let fibre := planarAllocatedFibreEquiv project H L lift
  let fast := Equiv.sigmaCongrRight (fun owner => Equiv.sigmaCongrRight (history owner))
  refine ⟨fibre.trans fast, fun owner u g => ?_⟩
  change fibre.symm ⟨owner,u,(history owner u).symm g⟩ = _
  exact planarAllocatedFibreEquiv_symm_apply project H L lift owner u ((history owner u).symm g)

end TiltedIsing.Impl.RG.Packet3
