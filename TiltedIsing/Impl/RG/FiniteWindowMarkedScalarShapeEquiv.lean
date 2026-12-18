-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
import all TiltedIsing.Impl.RG.RouteBReferenceCanonicalShape

/-! # Reindexing balanced scalar tuples by ordered occurrence shapes -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG

/-- The scalar cumulant tuples with equal black and white field counts.
The allocation records the owner of each original source slot, including repeated marks. -/
@[expose] def Packet9BalancedScalarTuple (r m : ℕ) :=
  {p : Σ _ : Fin m → Fin (r + 1), Fin (r + 1) → SelectedScalarInputWord //
    let f (i : Fin (r + 1)) := (p.2 i).1.val
    let enum := jetKernelOneStepInputEnum f
    let black (k : Fin (Fintype.card (Σ i, Fin (f i)))) : Prop :=
      ((p.2 (enum.symm k).1).2 (enum.symm k).2).1.2 = true
    Fintype.card {k // ¬ black k} = Fintype.card {k // black k}}

private theorem scalarShape_balanced {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    let enum := jetKernelOneStepInputEnum d.fields
    let black (k : Fin (Fintype.card (Σ i, Fin (d.fields i)))) : Prop :=
      (d.legs (enum.symm k).1 (enum.symm k).2).1.2 = true
    Fintype.card {k // ¬ black k} = Fintype.card {k // black k} := by
  classical
  intro enum black
  let e : {k // ¬ black k} ≃
      {k // (d.legs (enum.symm k).1 (enum.symm k).2).1.2 = false} :=
    Equiv.subtypeEquivRight (fun _ => ⟨Bool.eq_false_of_not_eq_true, fun h => by simp [black, h]⟩)
  exact Fintype.card_congr (e.trans ((packet9RouteBScalarFieldFibre d false).toEquiv.symm.trans
    (packet9RouteBScalarFieldFibre d true).toEquiv))

/-- At fixed connected order, each balanced tuple determines one scalar occurrence
shape. The inverse reads the original ordered field words and source owners. -/
noncomputable def packet9BalancedScalarTupleEquiv (r m : ℕ) :
    Packet9BalancedScalarTuple r m ≃
      {d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) // d.r = r} where
  toFun p := ⟨packet9RouteBScalarShapeOfWords (fun i => (p.val.2 i).1.property.1)
    (fun i => (p.val.2 i).1.property.2) (fun i => (p.val.2 i).2) p.val.1 p.property, rfl⟩
  invFun := fun ⟨d, hd⟩ => by
    subst r
    exact ⟨⟨fun l => (d.sourceSlots l).1, fun i =>
      ⟨⟨d.fields i, d.fields_even i, d.fields_positive i⟩, d.legs i⟩⟩, scalarShape_balanced d⟩
  left_inv := by
    rintro ⟨⟨a, p⟩, hp⟩
    apply Subtype.ext
    congr 1
  right_inv := by
    rintro ⟨d, hd⟩
    subst r
    apply Subtype.ext
    let alloc (l : Fin m) := (d.sourceSlots l).1
    let shape := packet9RouteBScalarShapeOfWords d.fields_even d.fields_positive d.legs
      alloc (scalarShape_balanced d)
    change shape = d
    refine packet9RouteBScalarShape_eq_of_words shape d rfl HEq.rfl HEq.rfl ?_
    exact packet9RouteBScalarShapeOfWords_sourceVertex _ _ _ _ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
