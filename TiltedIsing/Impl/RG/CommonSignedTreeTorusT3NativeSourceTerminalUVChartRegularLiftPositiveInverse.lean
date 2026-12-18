-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularLiftPositive

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- Restricting the all-order transport to its field rows retains the
same inverse on the original regular planar tuple and history. -/
theorem physicalT3_uvRegularPositiveLift_symm_val_of_degree
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E) :
    let I := {i : PhysicalT3UVChartFibre T w // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D w i.val i.property
    let J := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : {u : VacuumPlanarTuple T (Subtype.val ∘ w) owner // VacuumPlanarTupleRegular D u}),
        UVPlaneFastTupleHistory u.val.val.1
    let K := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    ∀ (F : (Σ i : I, (a i).Lifts hT) ≃ J)
      (hF : ∀ f, f.1.val.2.2.2.degree = (F f).2.2.2.degree)
      (j : {j : K // VacuumPlanarTupleRegular D j.2.2.1}),
        ((physicalT3_uvRegularPositiveLift_equiv_of_degree D hT w F hF).symm j).val =
          F.symm ⟨j.val.1,j.val.2.1,⟨j.val.2.2.1,j.property⟩,j.val.2.2.2.val⟩ := by
  intro I a J K F hF
  rintro ⟨⟨k,owner,u,⟨g,hg⟩⟩,hu⟩
  rfl

end TiltedIsing.Impl.RG.Packet3
