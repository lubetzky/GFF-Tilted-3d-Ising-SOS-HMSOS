-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedUpdate
import Mathlib.Tactic

/-! # Finite resolution of grouped field occurrences

The resolution chooses a point probe from each finite support, with
the original coefficient of that probe. The resulting list retains
all occurrences, including repeated choices across different terms.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private theorem list_sum_map_flatMap {α β R : Type*} [AddMonoid R]
    (l : List α) (f : α → List β) (g : β → R) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem list_sum_flatMap {α R : Type*} [AddMonoid R]
    (l : List α) (f : α → List R) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  simpa only [List.map_id] using list_sum_map_flatMap l f id

/-- Resolve the probes in the supplied order, retaining the scalar
weight on each singleton probe. -/
noncomputable def planeResolveFields {α : Type*} [DecidableEq α] :
    List α → (α → PlaneField) → List (α → PlaneField)
  | [], F => [F]
  | x :: xs, F => (F x).support.toList.flatMap fun a =>
      planeResolveFields xs (Function.update F x (Finsupp.single a (F x a)))

private theorem planeResolveFields_sum_of_additive {α : Type*} [DecidableEq α]
    (h : (α → PlaneField) → ℂ) (l : List α)
    (hh : ∀ (x : α), x ∈ l → ∀ (F : α → PlaneField) (A B : PlaneField),
      h (Function.update F x (A + B)) = h (Function.update F x A) + h (Function.update F x B))
    (F : α → PlaneField) :
    ((planeResolveFields l F).map h).sum = h F := by
  induction l generalizing F with
  | nil => simp [planeResolveFields]
  | cons x xs ih =>
    have hhx := hh x (List.mem_cons_self ..)
    have htail := ih (fun y hy => hh y (List.mem_cons_of_mem _ hy))
    let H : PlaneField →+ ℂ :=
      { toFun := fun A => h (Function.update F x A)
        map_zero' := by
          have ha := hhx F 0 0
          simp only [zero_add] at ha
          exact (add_right_cancel (by
            simpa only [zero_add] using ha : 0 + h (Function.update F x 0) =
              h (Function.update F x 0) + h (Function.update F x 0))).symm
        map_add' := hhx F }
    rw [planeResolveFields, list_sum_map_flatMap]
    simp_rw [htail]
    change (((F x).support.toList).map (fun a => H (Finsupp.single a (F x a)))).sum = _
    rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset, ← map_sum]
    change H ((F x).sum Finsupp.single) = _
    rw [Finsupp.sum_single]
    change h (Function.update F x (F x)) = h F
    rw [Function.update_eq_self]

/-- Every slot in the resolution list has become a singleton probe.
Its position and scalar retain the corresponding choice in the list. -/
theorem planeResolveFields_is_single {α : Type*} [DecidableEq α]
    (l : List α) (F G : α → PlaneField) (h : G ∈ planeResolveFields l F)
    (x : α) (hx : x ∈ l) :
    ∃ (a : Leg) (z : ℂ), G x = Finsupp.single a z := by
  classical
  induction l generalizing F with
  | nil => simp at hx
  | cons y ys ih =>
    rw [planeResolveFields, List.mem_flatMap] at h
    obtain ⟨a, ha, hG⟩ := h
    by_cases hx' : x ∈ ys
    · exact ih _ hG hx'
    · have hxy : x = y := (List.mem_cons.mp hx).resolve_right hx'
      subst y
      have haven (l : List α) (E : α → PlaneField)
          (hG : G ∈ planeResolveFields l E) (hxl : x ∉ l) : G x = E x := by
        induction l generalizing E with
        | nil =>
          rw [planeResolveFields, List.mem_singleton] at hG
          subst G
          rfl
        | cons y ys ih =>
          rw [planeResolveFields, List.mem_flatMap] at hG
          obtain ⟨b, _, hb⟩ := hG
          have hn : x ≠ y := fun h => hxl (List.mem_cons.mpr (Or.inl h))
          have hl : x ∉ ys := fun h => hxl (List.mem_cons.mpr (Or.inr h))
          exact (ih _ hb hl).trans (Function.update_of_ne hn _ _)
      exact ⟨a, F x a, (haven ys _ hG hx').trans (Function.update_self ..)⟩

private theorem list_sum_map_mul (l : List ℂ) (a : ℂ) :
    (l.map (a * ·)).sum = a * l.sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem list_sum_map_mul_comp {α : Type*} (l : List α) (a : ℂ) (f : α → ℂ) :
    (l.map (fun x => a * f x)).sum = a * (l.map f).sum := by
  simpa only [List.map_map, Function.comp_def] using list_sum_map_mul (l.map f) a

end TiltedIsing.Impl.Reference.GMT17Native
