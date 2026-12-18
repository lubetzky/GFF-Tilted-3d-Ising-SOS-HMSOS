-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlaneFibreTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularIndex
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularRegroupInverse

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The inverse of the all-order transport gives the lift determined by
the original planar tuple, using the supplied fixed-tuple history map. -/
theorem physicalT3_uvSmoothChartRegularPlaneOrders_equiv_with_inverse
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E) :
    let I := {i : PhysicalT3UVChartFibre T word // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D word i.val i.property
    let U k (owner : Fin (m+1) → Fin (k+1)) :=
      {u : VacuumPlanarTuple T (Subtype.val ∘ word) owner // VacuumPlanarTupleRegular D u}
    let J k := Σ (owner : Fin (m+1) → Fin (k+1)) (u : U k owner), UVPlaneFastTupleHistory u.val.val.1
    ∀ (history : ∀ k (owner : Fin (m+1) → Fin (k+1)) (u : U k owner),
        UVNativeTupleHistory (vacuumRegularPlanarTupleProject D T hT word owner u).val ≃
          UVPlaneFastTupleHistory u.val.val.1),
    ∃ F : (Σ i : I, (a i).Lifts hT) ≃ Σ k : ℕ, J k,
      ∀ k (owner : Fin (m+1) → Fin (k+1)) (u : U k owner) (g : UVPlaneFastTupleHistory u.val.val.1),
        let p := vacuumRegularPlanarTupleProject D T hT word owner u
        let h := (history k owner u).symm g
        let A : PhysicalFieldRegularAllocatedHistory D T word k 1 :=
          ⟨owner,p,(h.assign (n := 1) (fun _ => 0)).2⟩
        F.symm ⟨k,owner,u,g⟩ =
          ⟨⟨⟨k,owner,⟨p.val,p.property.2⟩,h⟩,p.property.1⟩,(A.planarLiftEquiv hT).symm ⟨u,rfl⟩⟩ := by
  intro I a U J history
  obtain ⟨R, hR⟩ := physicalT3_uvSmoothChartRegularLift_regroup_with_inverse D hT word
  let f k := (physicalFieldRegularPlaneFastFibre_equiv_of_historyEquivs D hT word (history k)).choose
  refine ⟨R.trans (Equiv.sigmaCongrRight f), ?_⟩
  intro k owner u g p h A
  have hf := (physicalFieldRegularPlaneFastFibre_equiv_of_historyEquivs D hT word (history k)).choose_spec
    owner u g
  change (f k).symm ⟨owner,u,g⟩ = ⟨⟨owner,p,h⟩,(A.planarLiftEquiv hT).symm ⟨u,rfl⟩⟩ at hf
  change R.symm ⟨k,(f k).symm ⟨owner,u,g⟩⟩ = _
  rw [hf]
  exact hR k ⟨owner,p,h⟩ ((A.planarLiftEquiv hT).symm ⟨u,rfl⟩)

end TiltedIsing.Impl.RG.Packet3
