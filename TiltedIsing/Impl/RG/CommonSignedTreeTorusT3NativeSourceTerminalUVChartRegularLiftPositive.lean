-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularPlanePositive

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- A degree-preserving transport of regular lifts restricts to the
positive-degree index used by the planar winding term. -/
@[expose] noncomputable def physicalT3_uvRegularPositiveLift_equiv_of_degree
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
    ∀ (F : (Σ i : I, (a i).Lifts hT) ≃ J),
      (∀ f, f.1.val.2.2.2.degree = (F f).2.2.2.degree) →
      {f : (Σ i : I, (a i).Lifts hT) // 2 ≤ f.1.val.2.2.2.degree} ≃
        {j : K // VacuumPlanarTupleRegular D j.2.2.1} := by
  intro I a J K F hF
  let R : {j : J // 2 ≤ j.2.2.2.degree} ≃
      Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : {u : VacuumPlanarTuple T (Subtype.val ∘ w) owner // VacuumPlanarTupleRegular D u}),
        {h : UVPlaneFastTupleHistory u.val.val.1 // 2 ≤ h.degree} :=
    { toFun := fun ⟨⟨k, owner, u, h⟩, hh⟩ => ⟨k, owner, u, ⟨h, hh⟩⟩
      invFun := fun ⟨k, owner, u, ⟨h, hh⟩⟩ => ⟨⟨k, owner, u, h⟩, hh⟩
      left_inv := by rintro ⟨⟨k, owner, u, h⟩, hh⟩; rfl
      right_inv := by rintro ⟨k, owner, u, ⟨h, hh⟩⟩; rfl }
  let X := Σ i : I, (a i).Lifts hT
  let p (f : X) := 2 ≤ f.1.val.2.2.2.degree
  let q (j : J) := 2 ≤ j.2.2.2.degree
  have hmem (f : X) : p f ↔ q (F f) := (congrArg (fun n : ℕ => 2 ≤ n) (hF f)).to_iff
  let Fp : Subtype p ≃ Subtype q := F.subtypeEquiv hmem
  exact (Fp.trans R).trans (physicalT3_uvRegularPlanePositive_regroup D w).symm

end TiltedIsing.Impl.RG.Packet3
