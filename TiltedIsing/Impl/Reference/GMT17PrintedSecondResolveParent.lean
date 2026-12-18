-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import all TiltedIsing.Impl.Reference.GMT17PrintedTopFastColors
import all TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
import Mathlib.Tactic

/-! # Resolving finite field differences at an ordered parent selection -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem parentExternal_update_at {α : Type*} [DecidableEq α] {n : ℕ}
    (e : Fin n ↪ α) (c : Fin n → Fin 4) (k : Fin n → Momentum)
    (F : α → PlaneField) (i : Fin n) (x : PlaneField) :
    (∏ j, fieldSymbol (c j) (k j) (Function.update F (e i) x (e j))) =
      fieldSymbol (c i) (k i) x *
        ∏ j ∈ Finset.univ.erase i, fieldSymbol (c j) (k j) (F (e j)) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (fun he => (Finset.mem_erase.mp hj).1 (e.injective he))]

private noncomputable def parentOrderedMultilinear {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    MultilinearMap ℂ (fun _ : PlaneSlot degree => PlaneField) ℂ := by
  classical
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let S := planeInternalSlots D
  have hS : S.Nodup := (planeSlots_nodup degree).filter _
  have hmem (b : PlaneSlot degree) : b ∈ S ↔ b ∉ Set.range e := by
    simp only [S, planeInternalSlots, List.mem_filter, planeSlots_mem, true_and, decide_eq_true_eq]
    rfl
  let G (F : PlaneSlot degree → PlaneField) := planeGroupedConnectedPfaffian C Sigma.fst S F
  let A (F : PlaneSlot degree → PlaneField) := ∏ i, fieldSymbol (c i) (k i) (F (e i))
  have hform (F : PlaneSlot degree → PlaneField) :
      parentOrderedSymbol C F e c k =
        if S.isEmpty then 0 else planeExternalSign D * G F * A F := rfl
  have hG_ext (F : PlaneSlot degree → PlaneField) (i : Fin (2 * (d + 1))) (x : PlaneField) :
      G (Function.update F (e i) x) = G F := by
    apply planeGroupedConnectedPfaffian_congr
    intro b hb
    exact Function.update_of_ne (fun h => (hmem b).mp hb ⟨i, h.symm⟩) _ _
  have hA_fast (F : PlaneSlot degree → PlaneField) (i) (hi : i ∉ Set.range e) (x : PlaneField) :
      A (Function.update F i x) = A F := by
    exact Finset.prod_congr rfl fun j _ => by rw [Function.update_of_ne (fun h => hi ⟨j, h⟩)]
  let eqSlots : DecidableEq (PlaneSlot degree) := inferInstance
  refine ⟨fun F => parentOrderedSymbol C F e c k, ?_, ?_⟩
  · intro dec F i x y
    have hd : dec = eqSlots := Subsingleton.elim _ _
    subst dec
    simp only [hform]
    split_ifs
    · simp
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        simp only [hG_ext, A, parentExternal_update_at, map_add]
        ring
      · have h := planeGroupedConnectedPfaffian_difference C Sigma.fst ((hmem i).2 hi) hS
          (F := Function.update F i x) (G := Function.update F i (x + y)) (H := Function.update F i y)
          (by simp only [Function.update_self, add_sub_cancel_right])
          (fun b hb => by simp only [Function.update_of_ne hb, and_self])
        change G (Function.update F i x) = G (Function.update F i (x + y)) -
          G (Function.update F i y) at h
        rw [eq_add_of_sub_eq h.symm]
        simp only [hA_fast F _ hi]
        ring
  · intro dec F i a x
    have hd : dec = eqSlots := Subsingleton.elim _ _
    subst dec
    simp only [hform]
    split_ifs
    · simp
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        simp only [hG_ext, A, parentExternal_update_at, map_smul, smul_eq_mul]
        ring
      · have h := groupedPfaffian_update_smul C Sigma.fst hS ((hmem i).2 hi) F x a
        change G (Function.update F i (a • x)) = a • G (Function.update F i x) at h
        simp only [h, hA_fast F _ hi, smul_eq_mul]
        ring

/-- Expand every field occurrence in a prepared parent into its finite
point support. The expansion is valid for the quadratic stencil and
all three quartic differences. The signed connected Pfaffian and the
ordered retained embedding stay fixed in each coefficient. -/
theorem parentOrderedSymbol_eq_sum_points {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (F : PlaneSlot degree → PlaneField)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) (T : Finset Leg)
    (hT : ∀ b, (F b).support ⊆ T) :
    parentOrderedSymbol C F e c k =
      ∑ u : PlaneSlot degree → T, (∏ b, F b (u b).val) *
        parentOrderedSymbol C (fun b => planeFieldAt (u b).val) e c k := by
  classical
  let L := parentOrderedMultilinear C e c k
  have hF (b : PlaneSlot degree) :
      (∑ x : T, (F b x.val) • planeFieldAt x.val) = F b := by
    ext y
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      planeFieldAt, Finsupp.single_apply]
    by_cases hy : y ∈ T
    · rw [Finset.sum_eq_single_of_mem ⟨y, hy⟩ (Finset.mem_univ _) (fun x _ hx => ?_)]
      · simp
      · have hx' : x.val ≠ y := fun hh => hx (Subtype.ext hh)
        simp [hx']
    · have hn : F b y = 0 := Finsupp.notMem_support_iff.mp (fun h => hy (hT b h))
      rw [hn]
      exact Finset.sum_eq_zero fun x _ => by
        have hx : x.val ≠ y := fun h => hy (h ▸ x.property)
        simp [hx]
  have h := L.map_sum (g := fun b (x : T) => F b x.val • planeFieldAt x.val)
  simp_rw [hF, L.map_smul_univ, smul_eq_mul] at h
  exact h

/-- All resolved terms of a finite fast parent, including its signed
external ordering, can be indexed by a single assignment of one point
leg to each occurrence. This applies to the finite prepared child
words of (6.58), pp. 58–59. -/
theorem contractFastWords_symbol_sum_points (j : ℕ) (z : ℝ) {s : ℕ}
    (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let degree := fun i => (M i).1
    let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
    let T : Finset Leg := Finset.univ.biUnion fun b => (field b).support
    (contractFastWords j z M).symbol d c k =
      ((s + 1).factorial : ℂ)⁻¹ * (∏ i, (M i).2.weight) *
        ∑ e, ∑ u : PlaneSlot degree → T, (∏ b, field b (u b).val) *
          parentOrderedSymbol (dressedLine j z) (fun b => planeFieldAt (u b).val) e c k := by
  classical
  intro degree field T
  rw [contractFastWords_symbol_ordered]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  exact parentOrderedSymbol_eq_sum_points _ field e c k T fun b x hx =>
    Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hx⟩

end TiltedIsing.Impl.Reference.GMT17Printed
