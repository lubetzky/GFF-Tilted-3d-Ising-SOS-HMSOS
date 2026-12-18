-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceVacuumDatum
public import TiltedIsing.Impl.RG.SelectedScalarShapeTupleEquiv
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumDatum
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumDegree

/-! # Restoring the plane scalar tuple from complete Item 5 words -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open FirstTreeFieldRole

/-- A vacuum datum with its complete plane leg labels and the ordered
source allocation gives a balanced scalar tuple at the same arity. -/
@[expose] noncomputable def routeBVacuumScalarTuple
    {r : ℕ} (d : SourceRGVacuumColorDatum (r+1))
    (legs : ∀ i, Fin (d.degree i + 2) → SelectedPlaneLeg)
    (hlegs : ∀ i k, (legs i k).1.2 = d.color i k)
    (allocate : Fin 2 → Fin (r+1)) : SelectedP180ScalarTuple r where
  fields i := d.degree i + 2
  fields_even := d.even
  fields_positive := fun i => by omega
  legs := legs
  allocate := allocate
  balanced := by
    let f i := d.degree i + 2
    let E := jetKernelOneStepInputEnum f
    let isBlack (k : Fin (Fintype.card (Σ i, Fin (f i)))) :=
      (legs (E.symm k).1 (E.symm k).2).1.2 = true
    let role := jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
    have hRole (k) : role k = if isBlack k then fastBlack else fastWhite := by
      have hS : (d.selection (E.symm k).1).val = ∅ :=
        Finset.card_eq_zero.mp ((d.selection (E.symm k).1).property.trans
          (d.retained_eq_zero (E.symm k).1))
      change (if (E.symm k).2 ∈ (d.selection (E.symm k).1).val then external
        else if (jetKernelOneStepColorRepresentative
          (d.color (E.symm k).1 (E.symm k).2)).1.val % 2 = 0 then fastBlack else fastWhite) = _
      rw [hS]
      simp only [Finset.notMem_empty, ite_false, isBlack, hlegs]
      cases d.color (E.symm k).1 (E.symm k).2 <;> simp [jetKernelOneStepColorRepresentative]
    let eW : {k // ¬ isBlack k} ≃ {k // role k = fastWhite} :=
      Equiv.subtypeEquivRight fun k => by rw [hRole]; by_cases h : isBlack k <;> simp [h]
    let eB : {k // isBlack k} ≃ {k // role k = fastBlack} :=
      Equiv.subtypeEquivRight fun k => by rw [hRole]; by_cases h : isBlack k <;> simp [h]
    exact (Fintype.card_congr eW).trans (d.balanced.trans (Fintype.card_congr eB).symm)

/-- Taking the vacuum datum of the restored shape recovers the original
Item 5 datum. In particular there is no second selection multiplicity. -/
theorem routeBVacuumScalarTuple_shape_datum
    {r : ℕ} (d : SourceRGVacuumColorDatum (r+1))
    (legs : ∀ i, Fin (d.degree i + 2) → SelectedPlaneLeg)
    (hlegs : ∀ i k, (legs i k).1.2 = d.color i k)
    (allocate : Fin 2 → Fin (r+1)) :
    let s := selectedP180ScalarTupleEquiv r (routeBVacuumScalarTuple d legs hlegs allocate)
    cast (congrArg (fun n => SourceRGVacuumColorDatum (n + 1)) s.property)
      (routeBVacuumDatum s.val) = d := by
  intro s
  let tuple := routeBVacuumScalarTuple d legs hlegs allocate
  let shape := selectedP180ScalarShapeOfWords tuple.fields_even tuple.fields_positive
    tuple.legs tuple.allocate tuple.balanced
  change routeBVacuumDatum shape = d
  have hd : (routeBVacuumDatum shape).degree = d.degree := by
    funext i
    have h := routeBVacuumDatum_degree shape i
    change (routeBVacuumDatum shape).degree i + 2 = d.degree i + 2 at h
    exact Nat.add_right_cancel h
  let left : {a : SourceRGVacuumColorDatum (r+1) // a.degree = d.degree} :=
    ⟨routeBVacuumDatum shape, hd⟩
  let right : {a : SourceRGVacuumColorDatum (r+1) // a.degree = d.degree} := ⟨d,rfl⟩
  refine congrArg Subtype.val (vacuumDegreeFiber_color_injective _ (a₁ := left) (a₂ := right) ?_)
  funext i k
  dsimp only [left, right]
  unfold routeBVacuumDatum
  change (legs i (Fin.cast _ (Fin.cast _ k))).1.2 = d.color i k
  refine (hlegs i _).trans (congrArg (d.color i) ?_)
  exact Fin.ext rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
