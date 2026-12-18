-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularSignedCut
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularLiftPositiveInverse

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The restricted inverse on an original planar row uses the inverse signed
history and the lift of that planar tuple. -/
theorem physicalT3_uvRegularPositiveLift_symm_of_signedSlots
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m k : ℕ} (w : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (u : {u : VacuumPlanarTuple T (Subtype.val ∘ w) owner // VacuumPlanarTupleRegular D u})
    (g : {h : UVPlaneFastTupleHistory u.val.val.1 // 2 ≤ h.degree}) :
    let history _ owner u :=
      (physicalFieldRegularPlaneFastHistory_equiv_of_signedSlots D hT w owner u).choose_spec.choose
    let data := physicalT3_uvSmoothChartRegularPlaneOrders_equiv_with_inverse D hT w history
    ∀ hd : ∀ f, f.1.val.2.2.2.degree = (data.choose f).2.2.2.degree,
      let G := physicalT3_uvRegularPositiveLift_equiv_of_degree D hT w data.choose hd
      let p := vacuumRegularPlanarTupleProject D T hT w owner u
      let h := (history k owner u).symm g.val
      let A : PhysicalFieldRegularAllocatedHistory D T w k 1 :=
        ⟨owner,p,(h.assign (n := 1) (fun _ => 0)).2⟩
      (G.symm ⟨⟨k,owner,u.val,g⟩,u.property⟩).val =
        ⟨⟨⟨k,owner,⟨p.val,p.property.2⟩,h⟩,p.property.1⟩,
          (A.planarLiftEquiv hT).symm ⟨u,rfl⟩⟩ := by
  intro history data hd G p h A
  exact (physicalT3_uvRegularPositiveLift_symm_val_of_degree D hT w data.choose hd
    ⟨⟨k,owner,u.val,g⟩,u.property⟩).trans (data.choose_spec k owner u g.val)

end TiltedIsing.Impl.RG.Packet3
