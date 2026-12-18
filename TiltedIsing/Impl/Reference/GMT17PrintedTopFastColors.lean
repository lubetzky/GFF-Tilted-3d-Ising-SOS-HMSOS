-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import all TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
public import Mathlib.Data.Fintype.Sets
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic

/-! # Finite color expansion of the connected fast top word

The complete partition Pfaffian is multilinear in the distinguishable
fast occurrences. Resolving a bare field into its colors therefore
keeps the Pfaffian itself grouped at each assignment.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

private theorem planePfaffian_mul_weights {α : Type*} (C : α → α → ℂ) (weight : α → ℂ)
    (fuel : ℕ) (fast : List α) :
    planePfaffian (fun a b => (weight a * weight b) * C a b) fuel fast =
      (fast.map weight).prod * planePfaffian C fuel fast := by
  induction fuel generalizing fast with
  | zero => cases fast <;> simp [planePfaffian]
  | succ fuel ih =>
    cases fast with
    | nil => simp [planePfaffian]
    | cons a tail =>
      simp only [planePfaffian, Finset.mul_sum, List.map_cons, List.prod_cons]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih]
      have h := ((List.getElem_cons_eraseIdx_perm i.isLt).map weight).prod_eq
      simp only [List.map_cons, List.prod_cons, ← List.get_eq_getElem] at h
      rw [← h]
      ring

private theorem groupedPfaffian_smul_slots {α : Type*} {s : ℕ}
    (C : Leg → Leg → ℂ) (vertex : α → Fin s) (fast : List α)
    (F : α → PlaneField) (weight : α → ℂ) :
    planeGroupedConnectedPfaffian C vertex fast (fun b => weight b • F b) =
      (fast.map weight).prod * planeGroupedConnectedPfaffian C vertex fast F := by
  classical
  unfold planeGroupedConnectedPfaffian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have he (a b : α) :
      (if P.part (vertex a) = P.part (vertex b) then
        planeFieldCovariance C (weight a • F a) (weight b • F b) else 0) =
      (weight a * weight b) * (if P.part (vertex a) = P.part (vertex b) then
        planeFieldCovariance C (F a) (F b) else 0) := by
    split_ifs <;> simp [map_smul, LinearMap.smul_apply, smul_eq_mul] <;> ring
  simp_rw [he, planePfaffian_mul_weights]
  ring

/-- Extend a fast occurrence assignment by zero on the other slots. -/
noncomputable def extendFast {α : Type*} (fast : List α)
    (v : {b // b ∈ fast} → PlaneField) (b : α) : PlaneField := by
  classical
  exact if hb : b ∈ fast then v ⟨b, hb⟩ else 0

private theorem extendFast_of_mem {α : Type*} {fast : List α}
    (v : {b // b ∈ fast} → PlaneField) (b : {b // b ∈ fast}) :
    extendFast fast v b.val = v b := by
  classical
  simp [extendFast, b.property]

private theorem extendFast_update {α : Type*} [DecidableEq α] {fast : List α}
    [DecidableEq {b // b ∈ fast}] (v : {b // b ∈ fast} → PlaneField) (i : {b // b ∈ fast}) (y : PlaneField) :
    extendFast fast (Function.update v i y) =
      Function.update (extendFast fast v) i.val y := by
  classical
  funext b
  by_cases he : b = i.val
  · subst b
    rw [extendFast_of_mem, Function.update_self, Function.update_self]
  · by_cases hb : b ∈ fast
    · rw [Function.update_of_ne he]
      simp only [extendFast, dite_eq_left hb]
      exact Function.update_of_ne (fun ho => he (congrArg Subtype.val ho)) _ _
    · simp only [Function.update_of_ne he, extendFast, dite_eq_right hb]

private theorem list_prod_update_scalar {α : Type*} [DecidableEq α] {fast : List α}
    (hn : fast.Nodup) {i : α} (hi : i ∈ fast) (c : ℂ) :
    (fast.map (Function.update (fun _ => (1 : ℂ)) i c)).prod = c := by
  rw [← List.prod_toFinset _ hn]
  refine Finset.prod_eq_single_of_mem i (List.mem_toFinset.mpr hi) (fun j _ hj => ?_) |>.trans ?_
  · exact Function.update_of_ne hj _ _
  · exact Function.update_self _ _ _

private theorem groupedPfaffian_update_smul {α : Type*} [DecidableEq α] {s : ℕ}
    (C : Leg → Leg → ℂ) (vertex : α → Fin s) {fast : List α}
    (hn : fast.Nodup) {i : α} (hi : i ∈ fast) (v : α → PlaneField) (x : PlaneField) (c : ℂ) :
    planeGroupedConnectedPfaffian C vertex fast (Function.update v i (c • x)) =
      c • planeGroupedConnectedPfaffian C vertex fast (Function.update v i x) := by
  let weight := Function.update (fun _ : α => (1 : ℂ)) i c
  have he : Function.update v i (c • x) =
      fun b => weight b • (Function.update v i x b) := by
    funext b
    by_cases hb : b = i
    · subst b
      simp [weight]
    · simp [weight, Function.update_of_ne hb]
  rw [he, groupedPfaffian_smul_slots, list_prod_update_scalar hn hi c, smul_eq_mul]

private noncomputable def groupedPfaffian_multilinear {α : Type*} [DecidableEq α] {s : ℕ}
    (C : Leg → Leg → ℂ) (vertex : α → Fin s) (fast : List α) (hn : fast.Nodup) :
    MultilinearMap ℂ (fun _ : {b // b ∈ fast} => PlaneField) ℂ where
  toFun v := planeGroupedConnectedPfaffian C vertex fast (extendFast fast v)
  map_update_add' v i x y := by
    classical
    simp only [extendFast_update]
    have h := planeGroupedConnectedPfaffian_difference C vertex i.property hn
      (F := Function.update (extendFast fast v) i.val x)
      (G := Function.update (extendFast fast v) i.val (x + y))
      (H := Function.update (extendFast fast v) i.val y)
      (by simp only [Function.update_self, add_sub_cancel_right])
      (fun b hb => by simp only [Function.update_of_ne hb, and_self])
    exact (eq_sub_iff_add_eq.mp h).symm
  map_update_smul' v i c x := by
    classical
    simp only [extendFast_update]
    exact groupedPfaffian_update_smul C vertex hn i.property _ x c

/-- Resolve the four Majorana colors of each fast bare occurrence at
a fixed placement in (6.58)–(6.59), pp. 58–59. The truncated
Pfaffian keeps all of its partition and pairing signs. -/
theorem groupedPfaffian_bareFieldAt_eq_sum_colors {α : Type*} [DecidableEq α] {s : ℕ}
    (C : Leg → Leg → ℂ) (vertex : α → Fin s) (fast : List α)
    (hn : fast.Nodup) (site : α → Position) :
    planeGroupedConnectedPfaffian C vertex fast (fun b => bareFieldAt (site b)) =
      ∑ color : {b // b ∈ fast} → Fin 4,
        (∏ b : {b // b ∈ fast}, fermiPrefactor (color b) * fermiPhase (color b) (site b.val)) *
          planeGroupedConnectedPfaffian C vertex fast
            (extendFast fast (fun b => planeFieldAt (site b.val, color b))) := by
  classical
  let L := groupedPfaffian_multilinear C vertex fast hn
  let weight (b : {b // b ∈ fast}) (γ : Fin 4) :=
    fermiPrefactor γ * fermiPhase γ (site b.val)
  have h := L.map_sum
    (g := fun b γ => weight b γ • planeFieldAt (site b.val, γ))
  simp_rw [L.map_smul_univ, smul_eq_mul] at h
  calc
    _ = L (fun b => bareFieldAt (site b.val)) := by
      apply planeGroupedConnectedPfaffian_congr
      intro b hb
      exact (extendFast_of_mem (fun t : {b // b ∈ fast} => bareFieldAt (site t.val)) ⟨b, hb⟩).symm
    _ = _ := h

end TiltedIsing.Impl.Reference.GMT17Printed
