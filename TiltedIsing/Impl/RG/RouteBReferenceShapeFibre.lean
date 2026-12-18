-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCanonicalShape
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumDegree

/-! # The complete plane field words in an arbitrary-order vacuum allocation -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open FirstTreeFieldRole

private theorem packet9RouteBVacuumLegs_balanced
    {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (legs : ∀ i, Fin (d.degree i + 2) → SelectedPlaneLeg)
    (hlegs : ∀ i k, (legs i k).1.2 = d.color i k) :
    let f i := d.degree i + 2
    let E := jetKernelOneStepInputEnum f
    let isBlack (k : Fin (Fintype.card (Σ i, Fin (f i)))) :=
      (legs (E.symm k).1 (E.symm k).2).1.2 = true
    Fintype.card {k // ¬ isBlack k} = Fintype.card {k // isBlack k} := by
  intro f E isBlack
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

private theorem packet9RouteBVacuumDatum_of_words
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin m → Fin (r + 1))
    (legs : ∀ i, Fin (d.degree i + 2) → SelectedPlaneLeg)
    (hlegs : ∀ i k, (legs i k).1.2 = d.color i k) :
    packet9RouteBVacuumDatum (packet9RouteBScalarShapeOfWords d.even
      (fun i => by omega) legs owner (packet9RouteBVacuumLegs_balanced d legs hlegs)) = d := by
  let shape := packet9RouteBScalarShapeOfWords d.even (fun i => by omega) legs owner
    (packet9RouteBVacuumLegs_balanced d legs hlegs)
  have hd : (packet9RouteBVacuumDatum shape).degree = d.degree := by
    funext i
    have h := packet9RouteBVacuumDatum_degree shape i
    change (packet9RouteBVacuumDatum shape).degree i + 2 = d.degree i + 2 at h
    exact Nat.add_right_cancel h
  let left : {a : SourceRGVacuumColorDatum (r + 1) // a.degree = d.degree} :=
    ⟨packet9RouteBVacuumDatum shape, hd⟩
  let right : {a : SourceRGVacuumColorDatum (r + 1) // a.degree = d.degree} := ⟨d,rfl⟩
  refine congrArg Subtype.val (vacuumDegreeFiber_color_injective _ (a₁ := left) (a₂ := right) ?_)
  funext i k
  dsimp only [left, right]
  have h := packet9RouteBVacuumDatum_color shape i (Fin.cast (congrArg (· + 2) (congrFun hd i).symm) k)
  exact h.trans ((hlegs i _).trans (congrArg (d.color i) (Fin.ext rfl)))

private theorem packet9RouteBCastLegWords_heq
    {r : ℕ} {f g : Fin (r + 1) → ℕ}
    (h : f = g) (legs : ∀ i, Fin (g i) → SelectedPlaneLeg) :
    HEq (fun i (k : Fin (f i)) => legs i (Fin.cast (congrFun h i) k)) legs := by
  subst g
  rfl

/-- The full field labels left over after fixing arity, Wick colours and
the original source owners index the scalar shapes in that exact fibre.
The shape places the source ordinals in increasing order within each child. -/
noncomputable def packet9RouteBVacuumShapeFibreEquiv
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin m → Fin (r + 1)) :
    {legs : ∀ i, Fin (d.degree i + 2) → SelectedPlaneLeg //
      ∀ i k, (legs i k).1.2 = d.color i k} ≃
    {s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
      (⟨s.r, packet9RouteBVacuumDatum s, fun l => (s.sourceSlots l).1⟩ :
        Σ a : ℕ, SourceRGVacuumColorDatum (a + 1) × (Fin m → Fin (a + 1))) = ⟨r, d, owner⟩} := by
  let Labels := {legs : ∀ i, Fin (d.degree i + 2) → SelectedPlaneLeg //
    ∀ i k, (legs i k).1.2 = d.color i k}
  let Shape := SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
  let key (s : Shape) : Σ a : ℕ, SourceRGVacuumColorDatum (a + 1) × (Fin m → Fin (a + 1)) :=
    ⟨s.r, packet9RouteBVacuumDatum s, fun l => (s.sourceSlots l).1⟩
  let make (legs : Labels) :=
    packet9RouteBScalarShapeOfWords d.even (fun i => by omega) legs.val owner
      (packet9RouteBVacuumLegs_balanced d legs.val legs.property)
  have hOwner (legs : Labels) : (fun l => ((make legs).sourceSlots l).1) = owner :=
    funext fun l => Fin.ext (packet9RouteBScalarShapeOfWords_sourceVertex _ _ _ _ _ l)
  let into (legs : Labels) : {s : Shape // key s = ⟨r, d, owner⟩} :=
    ⟨make legs, by
      change (⟨r, packet9RouteBVacuumDatum (make legs), fun l => ((make legs).sourceSlots l).1⟩ :
        Σ a : ℕ, SourceRGVacuumColorDatum (a + 1) × (Fin m → Fin (a + 1))) = ⟨r, d, owner⟩
      rw [packet9RouteBVacuumDatum_of_words d owner legs.val legs.property, hOwner]⟩
  refine Equiv.ofBijective into ⟨?_, ?_⟩
  · intro a b h
    let words (s : Shape) : Σ a : ℕ, Σ f : Fin (a + 1) → ℕ, ∀ i, Fin (f i) → SelectedPlaneLeg :=
      ⟨s.r, s.fields, s.legs⟩
    have hw := congrArg words (congrArg Subtype.val h)
    change words (make a) = words (make b) at hw
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hw).2)).2)
  · rintro ⟨s, hs⟩
    have hr : s.r = r := congrArg Sigma.fst hs
    subst r
    have hp : (packet9RouteBVacuumDatum s, fun l => (s.sourceSlots l).1) = (d, owner) :=
      eq_of_heq (Sigma.mk.inj_iff.mp hs).2
    have hd : packet9RouteBVacuumDatum s = d := congrArg Prod.fst hp
    have ho : (fun l => (s.sourceSlots l).1) = owner := congrArg Prod.snd hp
    subst d
    subst owner
    let legs (i : Fin (s.r + 1)) (k : Fin ((packet9RouteBVacuumDatum s).degree i + 2)) :=
      s.legs i (Fin.cast (packet9RouteBVacuumDatum_degree s i) k)
    have hLegs (i) (k) : (legs i k).1.2 = (packet9RouteBVacuumDatum s).color i k :=
      (packet9RouteBVacuumDatum_color s i k).symm
    refine ⟨⟨legs, hLegs⟩, Subtype.ext ?_⟩
    change make ⟨legs, hLegs⟩ = s
    have hf := funext (packet9RouteBVacuumDatum_degree s)
    refine packet9RouteBScalarShape_eq_of_words _ _ rfl (heq_of_eq hf) ?_ ?_
    · exact packet9RouteBCastLegWords_heq hf s.legs
    · exact packet9RouteBScalarShapeOfWords_sourceVertex _ _ _ _ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
