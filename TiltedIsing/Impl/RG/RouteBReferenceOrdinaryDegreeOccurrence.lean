-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConnectedOccurrenceFibre

/-! # The ordinary occurrence bijection restricted to one field degree -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private abbrev Cut := Σ r, FiniteWindowGroupedCutIndex r

private noncomputable def cutDegree (q : Cut) := (finiteWindowGroupedCut q.2.1 q.2.2).degree

private abbrev Occurrence := Σ f : {n : ℕ // 0 < n}, Σ β : Fin f.val → SelectedPlaneLeg,
  {_d : SelectedPlaneShape (m := 0) β // True}

private def fixedOrdinaryShapeEquiv (f : ℕ) (hf : 0 < f) :
    {o : Occurrence // o.1.val = f} ≃ (Σ β : Fin f → SelectedPlaneLeg, SelectedPlaneShape (m := 0) β) where
  toFun o := by
    obtain ⟨⟨⟨n,_⟩,β,d⟩,h⟩ := o
    change n = f at h
    subst n
    exact ⟨β,d.val⟩
  invFun o := ⟨⟨⟨f,hf⟩,o.1,⟨o.2,trivial⟩⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨⟨n,_⟩,β,d⟩,h⟩
    change n = f at h
    subst n
    rfl
  right_inv := by rintro ⟨β,d⟩; rfl

/-- At a fixed positive field degree, the native cut and a permutation of
its output slots are equivalent to an outgoing leg list and one of its
actual ordinary occurrence shapes. -/
noncomputable def packet9RouteB_ordinaryCutOccurrenceEquiv_atDegree (f : ℕ) (hf : 0 < f) :
    (Σ q : {q : Σ r, FiniteWindowGroupedCutIndex r //
      (finiteWindowGroupedCut q.2.1 q.2.2).degree = f},
      Equiv.Perm (Fin (finiteWindowGroupedCut q.val.2.1 q.val.2.2).degree)) ≃
      (Σ β : Fin f → SelectedPlaneLeg, SelectedPlaneShape (m := 0) β) :=
  (Equiv.subtypeSigmaEquiv (fun q : Cut => Equiv.Perm (Fin (cutDegree q)))
    (fun q => cutDegree q = f)).symm.trans <|
    (Equiv.subtypeEquiv packet9RouteB_ordinaryCutOccurrenceEquiv
      (fun x => by
        rcases x with ⟨q,π⟩
        rw [packet9RouteB_ordinaryCutOccurrenceEquiv_apply q π]
        rfl)).trans (fixedOrdinaryShapeEquiv f hf)

/-- The degree restriction retains the sorted occurrence shape prescribed
by the unrestricted cut enumeration. -/
theorem packet9RouteB_ordinaryCutOccurrenceEquiv_atDegree_apply
    (q : Σ r, FiniteWindowGroupedCutIndex r)
    (π : Equiv.Perm (Fin (finiteWindowGroupedCut q.2.1 q.2.2).degree)) :
    let K := finiteWindowGroupedCut q.2.1 q.2.2
    packet9RouteB_ordinaryCutOccurrenceEquiv_atDegree K.degree K.degree_pos ⟨⟨q,rfl⟩,π⟩ =
      ⟨_, finiteWindowRetainedShape
        (fun i => (q.2.1 i).1.property.1) (fun i => (q.2.1 i).1.property.2) (fun i => (q.2.1 i).2) K
        (finiteWindowAllocationSlots (Fin.elim0 : Fin 0 → Fin (q.1+1)))
        (finiteWindowAllocationSlots_strictMono _) π⟩ := by
  intro K
  let o : Occurrence := ⟨⟨K.degree,K.degree_pos⟩, _, ⟨finiteWindowRetainedShape
    (fun i => (q.2.1 i).1.property.1) (fun i => (q.2.1 i).1.property.2) (fun i => (q.2.1 i).2) K
    (finiteWindowAllocationSlots (Fin.elim0 : Fin 0 → Fin (q.1+1)))
    (finiteWindowAllocationSlots_strictMono _) π,trivial⟩⟩
  have h := packet9RouteB_ordinaryCutOccurrenceEquiv_apply q π
  have hDegree : (packet9RouteB_ordinaryCutOccurrenceEquiv ⟨q,π⟩).1.val = K.degree :=
    congrArg (fun x : Occurrence => x.1.val) h
  have hSub : (⟨packet9RouteB_ordinaryCutOccurrenceEquiv ⟨q,π⟩,hDegree⟩ :
      {o : Occurrence // o.1.val = K.degree}) = ⟨o,rfl⟩ := Subtype.ext h
  exact congrArg (fixedOrdinaryShapeEquiv K.degree K.degree_pos) hSub

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
