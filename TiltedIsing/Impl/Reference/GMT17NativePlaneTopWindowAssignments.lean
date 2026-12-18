-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowOutputCount
import Mathlib.Tactic

/-! # Exact reindexing of retained selections and fast colors -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- Complete occurrence assignments that retain each required output
once. An integrated slot records its Majorana color. -/
abbrev PlaneTopExactAssignment (α : Type*) (k : ℕ) :=
  {f : α → Fin 4 ⊕ Fin k // ∀ j, ∃! b, f b = Sum.inr j}

/-- Ordered external labels and independently colored fast complement. -/
abbrev PlaneTopColoredSelection (α : Type*) (k : ℕ) :=
  Σ e : Fin k ↪ α, {b : α // b ∉ Set.range e} → Fin 4

private noncomputable def planeTopAssignmentEmbedding {α : Type*} {k : ℕ}
    (f : PlaneTopExactAssignment α k) : Fin k ↪ α :=
  ⟨fun j => Classical.choose (f.property j), fun i j he => by
    have hi := (Classical.choose_spec (f.property i)).1
    have hj := (Classical.choose_spec (f.property j)).1
    exact Sum.inr.inj (hi.symm.trans ((congrArg f.val he).trans hj))⟩

private theorem planeTopAssignmentEmbedding_apply {α : Type*} {k : ℕ}
    (f : PlaneTopExactAssignment α k) (j : Fin k) :
    f.val (planeTopAssignmentEmbedding f j) = Sum.inr j :=
  (Classical.choose_spec (f.property j)).1

private theorem planeTopAssignmentEmbedding_unique {α : Type*} {k : ℕ}
    (f : PlaneTopExactAssignment α k) {j : Fin k} {b : α} (hb : f.val b = Sum.inr j) :
    b = planeTopAssignmentEmbedding f j :=
  (Classical.choose_spec (f.property j)).2 b hb

private noncomputable def planeTopAssignmentColor {α : Type*} {k : ℕ} (f : PlaneTopExactAssignment α k)
    (b : {b : α // b ∉ Set.range (planeTopAssignmentEmbedding f)}) : Fin 4 :=
  (f.val b.val).elim id (fun _ => 0)

private noncomputable def planeTopAssignmentFromSelection {α : Type*} {k : ℕ}
    (u : PlaneTopColoredSelection α k) : PlaneTopExactAssignment α k := by
  classical
  let f (b : α) := if h : b ∈ Set.range u.1 then Sum.inr (Classical.choose h)
    else Sum.inl (u.2 ⟨b, h⟩)
  have he j : f (u.1 j) = Sum.inr j := by
    have h : u.1 j ∈ Set.range u.1 := Set.mem_range_self j
    rw [show f (u.1 j) = _ from dite_eq_left h, u.1.injective (Classical.choose_spec h)]
  refine ⟨f, fun j => ⟨u.1 j, he j, ?_⟩⟩
  intro b hb
  by_cases h : b ∈ Set.range u.1
  · have h' : Classical.choose h = j := Sum.inr.inj ((dite_eq_left h).symm.trans hb)
    exact (Classical.choose_spec h).symm.trans (congrArg u.1 h')
  · rw [show f b = Sum.inl (u.2 ⟨b, h⟩) from dite_eq_right h] at hb
    cases hb

/-- The exact-assignment family is bijective to the ordered selection
and its colored fast complement. No degree or output factorial enters
this bijection. -/
noncomputable def planeTopExactAssignmentEquiv {α : Type*} {k : ℕ} :
    PlaneTopExactAssignment α k ≃ PlaneTopColoredSelection α k where
  toFun f := ⟨planeTopAssignmentEmbedding f, planeTopAssignmentColor f⟩
  invFun := planeTopAssignmentFromSelection
  left_inv f := by
    classical
    apply Subtype.ext
    funext b
    by_cases h : b ∈ Set.range (planeTopAssignmentEmbedding f)
    · rw [show (planeTopAssignmentFromSelection ⟨planeTopAssignmentEmbedding f,
          planeTopAssignmentColor f⟩).val b = Sum.inr (Classical.choose h) from dite_eq_left h]
      exact ((congrArg f.val (Classical.choose_spec h).symm).trans
        (planeTopAssignmentEmbedding_apply f (Classical.choose h))).symm
    · rw [show (planeTopAssignmentFromSelection ⟨planeTopAssignmentEmbedding f,
          planeTopAssignmentColor f⟩).val b = Sum.inl (planeTopAssignmentColor f ⟨b, h⟩)
          from dite_eq_right h]
      cases hb : f.val b with
      | inl γ => simp [planeTopAssignmentColor, hb]
      | inr j => exact False.elim (h ⟨j, (planeTopAssignmentEmbedding_unique f hb).symm⟩)
  right_inv u := by
    classical
    let f := planeTopAssignmentFromSelection u
    have he : planeTopAssignmentEmbedding f = u.1 := by
      ext j
      have h : u.1 j ∈ Set.range u.1 := Set.mem_range_self j
      have hj : f.val (u.1 j) = Sum.inr j := by
        rw [show f.val (u.1 j) = Sum.inr (Classical.choose h) from dite_eq_left h,
          u.1.injective (Classical.choose_spec h)]
      exact (planeTopAssignmentEmbedding_unique f hj).symm
    refine Sigma.ext he ?_
    change HEq (planeTopAssignmentColor f) u.2
    have hp : (fun b : α => b ∉ Set.range (planeTopAssignmentEmbedding f)) =
        fun b => b ∉ Set.range u.1 := by rw [he]
    refine Function.hfunext (congrArg Subtype hp) ?_
    intro b b' hb
    have hv : b.val = b'.val := by
      have H {P Q : α → Prop} (eqP : P = Q) (x : Subtype P) (y : Subtype Q)
          (hxy : HEq x y) : x.val = y.val := by
        subst Q
        exact congrArg Subtype.val (eq_of_heq hxy)
      exact H hp b b' hb
    have hc : f.val b.val = Sum.inl (u.2 b') := by
      rw [hv]
      exact dite_eq_right b'.property
    apply heq_of_eq
    simp [planeTopAssignmentColor, hc]

end TiltedIsing.Impl.Reference.GMT17Native
