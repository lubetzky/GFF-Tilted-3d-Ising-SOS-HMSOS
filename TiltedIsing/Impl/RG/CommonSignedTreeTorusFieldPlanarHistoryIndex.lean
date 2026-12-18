-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLiftedPlanarRow

/-! # Fixed-order reindexing of the complete lifted field histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

private def planarHistoryFibreEquiv {P U : Type} (project : U → P) (H : P → Type)
    (L : ∀ p, H p → Type) (toTuple : ∀ p h, L p h ≃ {u : U // project u = p}) :
    (Σ (p : P) (h : H p), L p h) ≃ (Σ u : U, H (project u)) :=
  let F (p : P) := {u : U // project u = p}
  let swap (p : P) : (Σ _ : H p, F p) ≃ (Σ _ : F p, H p) :=
    (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)
  (Equiv.sigmaCongrRight (fun p => (Equiv.sigmaCongrRight (toTuple p)).trans (swap p))).trans
    ((Equiv.sigmaAssoc (fun p (_ : F p) => H p)).symm.trans
      (Equiv.sigmaCongr (Equiv.sigmaFiberEquiv project)
        (fun z => Equiv.cast (congrArg H z.2.property.symm))))

private def planarAllocatedFibreEquiv {A : Type} {P U : A → Type}
    (project : ∀ a, U a → P a) (H : ∀ a, P a → Type) (L : ∀ a p, H a p → Type)
    (toTuple : ∀ a p h, L a p h ≃ {u : U a // project a u = p}) :
    (Σ x : (Σ (a : A) (p : P a), H a p), L x.1 x.2.1 x.2.2) ≃
      (Σ (a : A) (u : U a), H a (project a u)) :=
  (Equiv.sigmaAssoc (fun a (x : Σ p : P a, H a p) => L a x.1 x.2)).trans
    (Equiv.sigmaCongrRight (fun a =>
      (Equiv.sigmaAssoc (L a)).trans (planarHistoryFibreEquiv (project a) (H a) (L a) (toTuple a))))

private theorem planarAllocatedFibreEquiv_symm_apply {A : Type} {P U : A → Type}
    (project : ∀ a, U a → P a) (H : ∀ a, P a → Type) (L : ∀ a p, H a p → Type)
    (toTuple : ∀ a p h, L a p h ≃ {u : U a // project a u = p})
    (a : A) (u : U a) (h : H a (project a u)) :
    (planarAllocatedFibreEquiv project H L toTuple).symm ⟨a,u,h⟩ =
      ⟨⟨a,project a u,h⟩,(toTuple a (project a u) h).symm ⟨u,rfl⟩⟩ := rfl

/-- Reindex the complete lifted field histories by the regular original
planar tuple before the compatible contraction and emitted assignment. -/
noncomputable def fieldRegularPlanarHistoryEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E) (n : ℕ) :
    let Owner := Fin (m+1) → Fin (k+1)
    let U (owner : Owner) := {u : VacuumPlanarTuple T (Subtype.val ∘ word) owner // VacuumPlanarTupleRegular D u}
    let H (owner : Owner) (p : VacuumRegularTorusAllocatedTuple D T word owner) :=
      TorusFirstStepBBFCoordinateIndex (d := n) (firstTreeInputWordFamily (physicalTorusOuterWords p.val))
        (fun l => (firstTreeInputSlotLabel (physicalTorusOuterWords p.val) l).2 != 0)
    (Σ a : PhysicalFieldRegularAllocatedHistory D T word k n, a.Lifts hT) ≃
      Σ (owner : Owner) (u : U owner), H owner (vacuumRegularPlanarTupleProject D T hT word owner u) := by
  intro Owner U H
  let I (owner : Owner) := VacuumRegularTorusAllocatedTuple D T word owner
  let P (owner : Owner) := vacuumRegularPlanarTupleProject D T hT word owner
  let a (owner : Owner) (p : I owner) (h : H owner p) :
      PhysicalFieldRegularAllocatedHistory D T word k n := ⟨owner,p,h⟩
  exact planarAllocatedFibreEquiv P H (fun owner p h => (a owner p h).Lifts hT)
    (fun owner p h => (a owner p h).planarLiftEquiv hT)

/-- The inverse restores the canonical lift of this original tuple
while keeping its dependent field history. -/
theorem fieldRegularPlanarHistoryEquiv_symm_apply
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E) (n : ℕ)
    (owner : Fin (m+1) → Fin (k+1))
    (u : {u : VacuumPlanarTuple T (Subtype.val ∘ word) owner // VacuumPlanarTupleRegular D u}) :
    let p := vacuumRegularPlanarTupleProject D T hT word owner u
    let W := physicalTorusOuterWords p.val
    ∀ h : TorusFirstStepBBFCoordinateIndex (d := n) (firstTreeInputWordFamily W)
      (fun l => (firstTreeInputSlotLabel W l).2 != 0),
    let a : PhysicalFieldRegularAllocatedHistory D T word k n := ⟨owner,p,h⟩
    (fieldRegularPlanarHistoryEquiv D hT word n).symm ⟨owner,u,h⟩ =
      ⟨a,(a.planarLiftEquiv hT).symm ⟨u,rfl⟩⟩ := by
  intro p W h a
  exact planarAllocatedFibreEquiv_symm_apply
    (fun owner => vacuumRegularPlanarTupleProject D T hT word owner)
    (fun _ p =>
      TorusFirstStepBBFCoordinateIndex (d := n)
        (firstTreeInputWordFamily (physicalTorusOuterWords p.val))
        (fun l => (firstTreeInputSlotLabel (physicalTorusOuterWords p.val) l).2 != 0))
    (fun owner p h => PhysicalFieldRegularAllocatedHistory.Lifts hT ⟨owner,p,h⟩)
    (fun owner p h => PhysicalFieldRegularAllocatedHistory.planarLiftEquiv hT ⟨owner,p,h⟩)
    owner u h

end TiltedIsing.Impl.RG.Packet3

