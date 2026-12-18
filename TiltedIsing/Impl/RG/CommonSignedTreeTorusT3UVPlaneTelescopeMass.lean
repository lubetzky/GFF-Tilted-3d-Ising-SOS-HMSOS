-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Order-summed telescoping of a product difference

For two families of complex numbers `a, b` indexed by slot and order, the order-sum over a set of
order tuples of the norm of `∏ b - ∏ a` is at most the sum over the slot `l` of the product of the
order-sums of the norms of `b` (slots before `l`), of `b - a` (slot `l`) and of `a` (slots after).
Moreover, when `a` and `b` are masked address sums over a common carrier `H` of rows `base`, with
`b` using every address of the order and `a` the addresses satisfying `good`, the bound is a sum over
address tuples of the product of masked rows: `b` unmasked before `l`, the complement of `good` at
`l`, and `good` after `l`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Finset
open scoped ENNReal

theorem uvPlane_enorm_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ) : ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]

theorem uvPlane_prod_split_fin {n : ℕ} {M : Type*} [CommMonoid M] (F : Fin n → M) (l : Fin n) :
    ∏ i, F i = (∏ j ∈ univ.filter (· < l), F j) * F l * ∏ j ∈ univ.filter (l < ·), F j := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not univ (· < l)]
  have h : univ.filter (fun i : Fin n => ¬ i < l) = insert l (univ.filter (l < ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
    constructor
    · intro h
      rcases h.lt_or_eq with h | h
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact h ▸ le_rfl
      · exact h.le
  rw [h, Finset.prod_insert (by simp)]
  ac_rfl

/-- Telescoping of a product difference summed over a set of order tuples. -/
theorem uvPlane_sum_enorm_prod_sub_le {r k : ℕ} (a b : Fin (r+1) → Fin (k+1) → ℂ)
    (B : Finset (Fin (r+1) → Fin (k+1))) :
    ∑ z ∈ B, ‖∏ i, b i (z i) - ∏ i, a i (z i)‖ₑ ≤
      ∑ l : Fin (r+1), ∏ i : Fin (r+1), ∑ u : Fin (k+1),
        (if i < l then ‖b i u‖ₑ else if i = l then ‖b i u - a i u‖ₑ else ‖a i u‖ₑ) := by
  classical
  have hid (z : Fin (r+1) → Fin (k+1)) : ∏ i, b i (z i) - ∏ i, a i (z i) =
      ∑ l : Fin (r+1), (b l (z l) - a l (z l)) * (∏ j ∈ univ.filter (· < l), b j (z j)) *
        ∏ j ∈ univ.filter (l < ·), a j (z j) := by
    have h := Finset.prod_add_ordered (univ : Finset (Fin (r+1))) (fun i => a i (z i))
      (fun i => b i (z i) - a i (z i))
    simp only [add_sub_cancel] at h
    rw [h]
    ring
  calc
    ∑ z ∈ B, ‖∏ i, b i (z i) - ∏ i, a i (z i)‖ₑ
        ≤ ∑ z ∈ B, ∑ l : Fin (r+1), ‖(b l (z l) - a l (z l)) *
            (∏ j ∈ univ.filter (· < l), b j (z j)) * ∏ j ∈ univ.filter (l < ·), a j (z j)‖ₑ := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hid z]
      exact enorm_sum_le _ _
    _ = ∑ l : Fin (r+1), ∑ z ∈ B, ∏ i : Fin (r+1),
          (if i < l then ‖b i (z i)‖ₑ else if i = l then ‖b i (z i) - a i (z i)‖ₑ
            else ‖a i (z i)‖ₑ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ => ?_
      rw [enorm_mul, enorm_mul, uvPlane_enorm_prod_eq, uvPlane_enorm_prod_eq]
      have hsplit : ∏ i : Fin (r+1),
          (if i < l then ‖b i (z i)‖ₑ else if i = l then ‖b i (z i) - a i (z i)‖ₑ
            else ‖a i (z i)‖ₑ) =
          (∏ j ∈ univ.filter (· < l), ‖b j (z j)‖ₑ) * ‖b l (z l) - a l (z l)‖ₑ *
            ∏ j ∈ univ.filter (l < ·), ‖a j (z j)‖ₑ := by
        rw [uvPlane_prod_split_fin (M := ℝ≥0∞) (fun i : Fin (r+1) =>
          (if i < l then ‖b i (z i)‖ₑ else if i = l then ‖b i (z i) - a i (z i)‖ₑ
            else ‖a i (z i)‖ₑ)) l]
        have e1 : ∏ j ∈ univ.filter (· < l), (if j < l then ‖b j (z j)‖ₑ else
            if j = l then ‖b j (z j) - a j (z j)‖ₑ else ‖a j (z j)‖ₑ) =
            ∏ j ∈ univ.filter (· < l), ‖b j (z j)‖ₑ :=
          Finset.prod_congr rfl fun j hj => ite_eq_left (Finset.mem_filter.mp hj).2
        have e3 : ∏ j ∈ univ.filter (l < ·), (if j < l then ‖b j (z j)‖ₑ else
            if j = l then ‖b j (z j) - a j (z j)‖ₑ else ‖a j (z j)‖ₑ) =
            ∏ j ∈ univ.filter (l < ·), ‖a j (z j)‖ₑ := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have h1 : ¬ j < l := not_lt.mpr (Finset.mem_filter.mp hj).2.le
          have h2 : j ≠ l := (Finset.mem_filter.mp hj).2.ne'
          rw [ite_eq_right h1, ite_eq_right h2]
        rw [e1, e3]
        simp
      rw [hsplit]
      ring
    _ ≤ ∑ l : Fin (r+1), ∑ z : Fin (r+1) → Fin (k+1), ∏ i : Fin (r+1),
          (if i < l then ‖b i (z i)‖ₑ else if i = l then ‖b i (z i) - a i (z i)‖ₑ
            else ‖a i (z i)‖ₑ) :=
      Finset.sum_le_sum fun l _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      exact (Fintype.prod_sum (fun i (u : Fin (k+1)) =>
        (if i < l then ‖b i u‖ₑ else if i = l then ‖b i u - a i u‖ₑ else ‖a i u‖ₑ))).symm

/-- The order sum of a masked address sum is dominated by the masked address row sum. -/
theorem uvPlane_sum_enorm_ord_le {k : ℕ} {H : Type*} [Fintype H] (ord : H → ℕ)
    (hord : ∀ j, ord j ≤ k) (c : H → ℂ) (p : H → Prop) [DecidablePred p] :
    ∑ u : Fin (k+1), ‖∑ j, if ord j = u.val ∧ p j then c j else 0‖ₑ ≤
      ∑ j, ‖if p j then c j else 0‖ₑ := by
  classical
  calc
    ∑ u : Fin (k+1), ‖∑ j, if ord j = u.val ∧ p j then c j else 0‖ₑ
        ≤ ∑ u : Fin (k+1), ∑ j, ‖if ord j = u.val ∧ p j then c j else 0‖ₑ :=
      Finset.sum_le_sum fun u _ => enorm_sum_le _ _
    _ = ∑ j, ∑ u : Fin (k+1), ‖if ord j = u.val ∧ p j then c j else 0‖ₑ := Finset.sum_comm
    _ = ∑ j, ‖if p j then c j else 0‖ₑ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hp : p j
      · rw [Finset.sum_eq_single (⟨ord j, Nat.lt_succ_of_le (hord j)⟩ : Fin (k+1))]
        · simp [hp]
        · intro u _ hu
          have : ord j ≠ u.val := fun h => hu (Fin.ext h.symm)
          simp [this]
        · simp
      · simp [hp]

/-- Representation step: the order-summed telescoping bound in terms of address rows. -/
theorem uvPlane_sum_enorm_prodDiff_le_of_rep {r k : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (ord : H → ℕ) (good : H → Prop) [DecidablePred good]
    (base : Fin (r+1) → H → ℂ) (a b : Fin (r+1) → ℕ → ℂ) (vf : ℂ)
    (ha : ∀ i, ∀ z ≤ k, a i z = ∑ j, if ord j = z ∧ good j then base i j else 0)
    (hb : ∀ i, ∀ z ≤ k, b i z = ∑ j, if ord j = z then base i j else 0)
    (hord : ∀ j, ord j ≤ k)
    (B : Finset (Fin (r+1) → Fin (k+1))) :
    ∑ z ∈ B, ‖vf * (∏ i, b i (z i).val - ∏ i, a i (z i).val)‖ₑ ≤
      ∑ l : Fin (r+1), ∑ j : Fin (r+1) → H, ‖vf * ∏ i : Fin (r+1),
        (if i < l then base i (j i) else if i = l then (if good (j i) then 0 else base i (j i))
          else (if good (j i) then base i (j i) else 0))‖ₑ := by
  classical
  have hF := uvPlane_sum_enorm_prod_sub_le (fun i (u : Fin (k+1)) => a i u.val)
    (fun i (u : Fin (k+1)) => b i u.val) B
  have hbd (i : Fin (r+1)) : ∑ u : Fin (k+1), ‖b i u.val‖ₑ ≤ ∑ j, ‖base i j‖ₑ := by
    have := uvPlane_sum_enorm_ord_le (k := k) ord hord (base i) (fun _ => True)
    simpa [hb i _ (Nat.le_of_lt_succ (Fin.is_lt _))] using this
  have hgd (i : Fin (r+1)) : ∑ u : Fin (k+1), ‖a i u.val‖ₑ ≤
      ∑ j, ‖if good j then base i j else 0‖ₑ := by
    refine le_of_eq_of_le ?_ (uvPlane_sum_enorm_ord_le (k := k) ord hord (base i) good)
    exact Finset.sum_congr rfl fun u _ => by rw [ha i _ (Nat.le_of_lt_succ (Fin.is_lt u))]
  have hdf (i : Fin (r+1)) : ∑ u : Fin (k+1), ‖b i u.val - a i u.val‖ₑ ≤
      ∑ j, ‖if ¬ good j then base i j else 0‖ₑ := by
    refine le_of_eq_of_le ?_ (uvPlane_sum_enorm_ord_le (k := k) ord hord (base i) (fun j => ¬ good j))
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hb i _ (Nat.le_of_lt_succ (Fin.is_lt u)), ha i _ (Nat.le_of_lt_succ (Fin.is_lt u)),
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : ord j = u.val <;> by_cases h2 : good j <;> simp [h1, h2]
  calc
    ∑ z ∈ B, ‖vf * (∏ i, b i (z i).val - ∏ i, a i (z i).val)‖ₑ
        = ‖vf‖ₑ * ∑ z ∈ B, ‖∏ i, b i (z i).val - ∏ i, a i (z i).val‖ₑ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => enorm_mul _ _
    _ ≤ ‖vf‖ₑ * ∑ l : Fin (r+1), ∏ i : Fin (r+1), ∑ u : Fin (k+1),
        (if i < l then ‖b i u.val‖ₑ else if i = l then ‖b i u.val - a i u.val‖ₑ
          else ‖a i u.val‖ₑ) := mul_le_mul' le_rfl hF
    _ ≤ ‖vf‖ₑ * ∑ l : Fin (r+1), ∏ i : Fin (r+1), ∑ j : H,
        ‖(if i < l then base i j else if i = l then (if good j then 0 else base i j)
          else (if good j then base i j else 0))‖ₑ := by
      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun l _ =>
        Finset.prod_le_prod fun i _ => ?_)
      by_cases h1 : i < l
      · simpa [h1] using hbd i
      · by_cases h2 : i = l
        · simpa [h1, h2] using hdf i
        · simpa [h1, h2] using hgd i
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fintype.prod_sum (fun i (j : H) => ‖(if i < l then base i j else
        if i = l then (if good j then 0 else base i j) else (if good j then base i j else 0))‖ₑ),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [enorm_mul, uvPlane_enorm_prod_eq]

end TiltedIsing.Impl.RG.Packet3
