-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedScalarShapeUniqueness

/-! # The balanced tuples are exactly the scalar shapes at one arity -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG

/-- Data of an ordered positive-field scalar tuple before introducing the
Wick indices. Source assignment is to a vertex, with each source retaining
its original index. -/
structure SelectedP180ScalarTuple (r : ℕ) where
  fields : Fin (r+1) → ℕ
  fields_even : ∀ i, Even (fields i)
  fields_positive : ∀ i, 0 < fields i
  legs : ∀ i, Fin (fields i) → SelectedPlaneLeg
  allocate : Fin 2 → Fin (r+1)
  balanced :
    let enum := jetKernelOneStepInputEnum fields
    let black (k : Fin (Fintype.card (Σ i, Fin (fields i)))) : Prop :=
      (legs (enum.symm k).1 (enum.symm k).2).1.2 = true
    Fintype.card {k // ¬ black k} = Fintype.card {k // black k}

/-- Regrouping the balanced ordinary and marked words at fixed
logarithmic order introduces one selected shape per tuple. -/
@[expose] noncomputable def selectedP180ScalarTupleEquiv (r : ℕ) :
    SelectedP180ScalarTuple r ≃ {d : SelectedP180ScalarShape // d.r = r} where
  toFun t := ⟨selectedP180ScalarShapeOfWords t.fields_even t.fields_positive t.legs
    t.allocate t.balanced, rfl⟩
  invFun := fun ⟨d,hd⟩ => by
    subst r
    exact ⟨d.fields,d.fields_even,d.fields_positive,d.legs,
      fun l => (d.sourceSlots l).1,selectedP180ScalarShape_balanced d⟩
  left_inv t := by
    cases t
    rfl
  right_inv := by
    rintro ⟨d,hd⟩
    subst r
    exact Subtype.ext (selectedP180ScalarShapeOfWords_self d)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
