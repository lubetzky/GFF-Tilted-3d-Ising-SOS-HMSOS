-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedScalarShapeTupleEquiv

/-! # The ordered allocation and word indices of a scalar tuple -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG

/-- A prepared positive-field word with its ordered leg labels. The
source count and colour are supplied by the allocation at its vertex. -/
abbrev SelectedScalarInputWord := Σ f : {f : ℕ // Even f ∧ 0 < f},
  Fin f.val → SelectedPlaneLeg

/-- Each balanced scalar tuple is one allocation of the two ordered
marks and one balanced product of positive-field words. -/
@[expose] noncomputable def selectedScalarTuple_allocatedWordsEquiv (r : ℕ) :
    SelectedP180ScalarTuple r ≃
      (Fin 2 → Fin (r+1)) × {word : Fin (r+1) → SelectedScalarInputWord //
        let fields (i : Fin (r+1)) := (word i).1.val
        let enum := jetKernelOneStepInputEnum fields
        let black (k : Fin (Fintype.card (Σ i, Fin (fields i)))) : Prop :=
          ((word (enum.symm k).1).2 (enum.symm k).2).1.2 = true
        Fintype.card {k // ¬ black k} = Fintype.card {k // black k}} where
  toFun t := (t.allocate, ⟨fun i => ⟨⟨t.fields i, t.fields_even i, t.fields_positive i⟩, t.legs i⟩,
    t.balanced⟩)
  invFun p :=
    { fields := fun i => (p.2.val i).1.val
      fields_even := fun i => (p.2.val i).1.property.1
      fields_positive := fun i => (p.2.val i).1.property.2
      legs := fun i => (p.2.val i).2
      allocate := p.1
      balanced := p.2.property }
  left_inv t := by cases t; rfl
  right_inv := by
    rintro ⟨a, ⟨p, hp⟩⟩
    rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
