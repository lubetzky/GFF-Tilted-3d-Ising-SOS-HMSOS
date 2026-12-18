-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceVacuumTuple
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumDatum

/-! # Complete leg words in a fixed Item 5 vacuum fibre -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem castLegWords_heq {r : ℕ} {f g : Fin (r+1) → ℕ}
    (h : f = g) (legs : ∀ i, Fin (g i) → SelectedPlaneLeg) :
    HEq (fun i (k : Fin (f i)) => legs i (Fin.cast (congrFun h i) k)) legs := by
  subst g
  rfl

/-- At a fixed colour datum and ordered source allocation, the remaining
shape data are precisely the chirality and derivative labels at each
original field slot. This also applies when both sources have one owner. -/
noncomputable def routeBVacuumShapeFibreEquiv
    {r : ℕ} (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin 2 → Fin (r+1)) :
    {legs : ∀ i, Fin (d.degree i + 2) → SelectedPlaneLeg //
      ∀ i k, (legs i k).1.2 = d.color i k} ≃
    {s : SelectedP180ScalarShape //
      (⟨s.r, routeBVacuumDatum s, fun l => (s.sourceSlots l).1⟩ :
        Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1))) = ⟨r, d, owner⟩} := by
  classical
  let make (legs : {legs : ∀ i, Fin (d.degree i + 2) → SelectedPlaneLeg //
      ∀ i k, (legs i k).1.2 = d.color i k}) :=
    selectedP180ScalarShapeOfWords d.even
      (fun i => show 0 < d.degree i + 2 by omega)
      legs.val owner (routeBVacuumScalarTuple d legs.val legs.property owner).balanced
  have hDatum (legs) : routeBVacuumDatum (make legs) = d :=
    routeBVacuumScalarTuple_shape_datum d legs.val legs.property owner
  have hOwner (legs) : (fun l => ((make legs).sourceSlots l).1) = owner := by
    funext l
    apply Fin.ext
    exact selectedP180ScalarShapeOfWords_sourceVertex _ _ _ _ _ l
  let into (legs : {legs : ∀ i, Fin (d.degree i + 2) → SelectedPlaneLeg //
      ∀ i k, (legs i k).1.2 = d.color i k}) :
      {s : SelectedP180ScalarShape //
        (⟨s.r, routeBVacuumDatum s, fun l => (s.sourceSlots l).1⟩ :
          Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1))) = ⟨r,d,owner⟩} :=
    ⟨make legs, by
      change (⟨r, routeBVacuumDatum (make legs), fun l => ((make legs).sourceSlots l).1⟩ :
        Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1))) = ⟨r,d,owner⟩
      rw [hDatum, hOwner]⟩
  refine Equiv.ofBijective into ⟨?_, ?_⟩
  · intro a b h
    have hShape : make a = make b := congrArg Subtype.val h
    have hs : (selectedP180ScalarTupleEquiv r)
        (routeBVacuumScalarTuple d a.val a.property owner) =
        (selectedP180ScalarTupleEquiv r)
        (routeBVacuumScalarTuple d b.val b.property owner) :=
      Subtype.ext hShape
    have ht := (selectedP180ScalarTupleEquiv r).injective hs
    have hWords := congrArg (fun t : SelectedP180ScalarTuple r =>
      (⟨t.fields, t.legs⟩ : Σ f : Fin (r+1) → ℕ, ∀ i, Fin (f i) → SelectedPlaneLeg)) ht
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp hWords).2)
  · rintro ⟨s, hs⟩
    have hr : s.r = r := congrArg Sigma.fst hs
    subst r
    have hp : (routeBVacuumDatum s, fun l => (s.sourceSlots l).1) = (d, owner) :=
      (Sigma.mk.inj_iff.mp hs).2 |> eq_of_heq
    have hd : routeBVacuumDatum s = d := congrArg Prod.fst hp
    have ho : (fun l => (s.sourceSlots l).1) = owner := congrArg Prod.snd hp
    subst d
    subst owner
    let legs (i : Fin (s.r+1)) (k : Fin ((routeBVacuumDatum s).degree i + 2)) :=
      s.legs i (Fin.cast (routeBVacuumDatum_degree s i) k)
    have hLegs (i) (k) : (legs i k).1.2 = (routeBVacuumDatum s).color i k := by
      unfold routeBVacuumDatum
      rfl
    refine ⟨⟨legs,hLegs⟩, Subtype.ext ?_⟩
    change make ⟨legs, hLegs⟩ = s
    refine selectedP180ScalarShape_eq_of_words (make ⟨legs, hLegs⟩) s rfl ?_ ?_ ?_
    · exact heq_of_eq (funext (routeBVacuumDatum_degree s))
    · exact castLegWords_heq (funext (routeBVacuumDatum_degree s)) s.legs
    · exact selectedP180ScalarShapeOfWords_sourceVertex _ _ _ _ _

/-- The forward fibre map uses the existing canonical scalar shape for the
given complete word and its source assignment. -/
theorem routeBVacuumShapeFibreEquiv_apply
    {r : ℕ} (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin 2 → Fin (r+1))
    (legs : {legs : ∀ i, Fin (d.degree i + 2) → SelectedPlaneLeg //
      ∀ i k, (legs i k).1.2 = d.color i k}) :
    (routeBVacuumShapeFibreEquiv d owner legs).val =
      (selectedP180ScalarTupleEquiv r
        (routeBVacuumScalarTuple d legs.val legs.property owner)).val := by
  unfold routeBVacuumShapeFibreEquiv
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
