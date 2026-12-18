-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularIndex

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- Group the actual lift indices by connected order with an inverse
that retains the particular allocated tuple, native history and lift. -/
theorem physicalT3_uvSmoothChartRegularLift_regroup_with_inverse
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E) :
    let I := {i : PhysicalT3UVChartFibre T word // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D word i.val i.property
    let P k (owner : Fin (m+1) → Fin (k+1)) := VacuumRegularTorusAllocatedTuple D T word owner
    let H k := Σ (owner : Fin (m+1) → Fin (k+1)) (p : P k owner), UVNativeTupleHistory p.val
    let b k (i : H k) : PhysicalFieldRegularAllocatedHistory D T word k 1 :=
      ⟨i.1,i.2.1,(i.2.2.assign (n := 1) (fun _ => 0)).2⟩
    ∃ R : (Σ i : I, (a i).Lifts hT) ≃ Σ k : ℕ, Σ i : H k, (b k i).Lifts hT,
      ∀ (k : ℕ) (i : H k) (u : (b k i).Lifts hT),
        R.symm ⟨k,i,u⟩ = ⟨⟨⟨k,i.1,⟨i.2.1.val,i.2.1.property.2⟩,i.2.2⟩,i.2.1.property.1⟩,u⟩ := by
  intro I a P H b
  let R : (Σ i : I, (a i).Lifts hT) ≃ Σ k : ℕ, Σ i : H k, (b k i).Lifts hT :=
    { toFun := fun ⟨⟨⟨k,owner,q,h⟩,hr⟩,u⟩ => ⟨k,⟨owner,⟨q.val,hr,q.property⟩,h⟩,u⟩
      invFun := fun ⟨k,⟨owner,p,h⟩,u⟩ => ⟨⟨⟨k,owner,⟨p.val,p.property.2⟩,h⟩,p.property.1⟩,u⟩
      left_inv := by rintro ⟨⟨⟨k,owner,⟨q,hi⟩,h⟩,hr⟩,u⟩; rfl
      right_inv := by rintro ⟨k,⟨owner,⟨p,hr,hi⟩,h⟩,u⟩; rfl }
  refine ⟨R, ?_⟩
  rintro k ⟨owner,p,h⟩ u
  rfl

end TiltedIsing.Impl.RG.Packet3
