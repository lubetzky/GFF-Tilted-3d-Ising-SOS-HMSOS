-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # Independent endpoint overcount for distinct tree markings

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Relaxing the distinctness constraints produces independent
endpoint choices for each tree edge. The inequalities retain arbitrary
vertex degrees and introduce no factor depending on the number of inputs.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Sum of endpoint propagator norms for one prescribed unordered edge.
The two possible black/white orientations are both retained. -/
@[expose] noncomputable def firstTreeEdgeWeight {q : ℕ}
    (e : ForestPair V) (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) : ℝ :=
  ∑ i, ∑ j, if s(b i,w j) = s(e.1.1,e.1.2) then ‖C i j‖ else 0

/-- Sum of the actual covariance products over distinct, compatible
occurrence histories. It does not include residual determinant factors. -/
@[expose] noncomputable def firstTreeHistoryNormSum (es : List (ForestPair V))
    {q : ℕ} (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) : ℝ :=
  ∑ h ∈ compatibleContractionHistories es b w, ‖contractionCovarianceProduct C h‖

theorem firstTreeEdgeWeight_nonneg {q : ℕ}
    (e : ForestPair V) (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) :
    0 ≤ firstTreeEdgeWeight e b w C := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs <;> positivity

private theorem sum_embedding_le {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ i, f (e i)) ≤ ∑ j, f j := by
  calc
    _ = ∑ j ∈ Finset.univ.map e, f j := by rw [Finset.sum_map]
    _ ≤ ∑ j, f j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ => hf j)

/-- Deleting already contracted occurrence slots can only reduce the
available endpoint sum for every later edge. -/
theorem firstTreeEdgeWeight_submatrix_le {q r : ℕ}
    (e : ForestPair V) (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ)
    (i j : Fin r ↪ Fin q) :
    firstTreeEdgeWeight e (b ∘ i) (w ∘ j) (C.submatrix i j) ≤
      firstTreeEdgeWeight e b w C := by
  unfold firstTreeEdgeWeight
  calc
    _ ≤ ∑ a : Fin r, ∑ d : Fin q,
        if s(b (i a),w d) = s(e.1.1,e.1.2) then ‖C (i a) d‖ else 0 := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [Function.comp_apply, Matrix.submatrix_apply] using
        sum_embedding_le j
          (fun d => if s(b (i a),w d) = s(e.1.1,e.1.2) then ‖C (i a) d‖ else 0)
          (fun d => by split_ifs <;> positivity)
    _ ≤ _ := sum_embedding_le i
      (fun a => ∑ d : Fin q,
        if s(b a,w d) = s(e.1.1,e.1.2) then ‖C a d‖ else 0) (fun a => by
      apply Finset.sum_nonneg
      intro d _
      split_ifs <;> positivity)

/-- Removing the first contracted pair gives the exact recursive norm
sum; compatibility is checked at each step before the remaining choices. -/
theorem firstTreeHistoryNormSum_cons (e : ForestPair V) (es : List (ForestPair V))
    {q : ℕ} (b w : Fin (q+1) → V) (C : Matrix (Fin (q+1)) (Fin (q+1)) ℂ) :
    firstTreeHistoryNormSum (e::es) b w C =
      ∑ i, ∑ j, (if s(b i,w j) = s(e.1.1,e.1.2) then ‖C i j‖ else 0) *
        firstTreeHistoryNormSum es (b ∘ i.succAbove) (w ∘ j.succAbove)
          (C.submatrix i.succAbove j.succAbove) := by
  unfold firstTreeHistoryNormSum compatibleContractionHistories
  simp only [Finset.sum_filter]
  change (∑ h : Fin (q+1) × Fin (q+1) × ContractionHistory q es.length, _) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : s(b i,w j) = s(e.1.1,e.1.2)
  · simp only [ContractionHistoryCompatible, hij, true_and, ite_true,
      contractionCovarianceProduct, norm_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    split_ifs <;> simp
  · simp [ContractionHistoryCompatible, hij]

/-- The sum over distinct compatible markings is at most the product of
independent endpoint sums. This proves the endpoint-overcount step without
assuming that distinctness survives the relaxation. -/
theorem firstTreeHistoryNormSum_le (es : List (ForestPair V))
    {q : ℕ} (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) :
    firstTreeHistoryNormSum es b w C ≤ (es.map fun e => firstTreeEdgeWeight e b w C).prod := by
  induction es generalizing q with
  | nil =>
    unfold firstTreeHistoryNormSum compatibleContractionHistories
    simp only [Finset.sum_filter]
    letI : Subsingleton (ContractionHistory q 0) := by
      cases q <;> exact inferInstanceAs (Subsingleton Unit)
    simp only [ContractionHistoryCompatible, contractionCovarianceProduct, norm_one,
      ite_true, Finset.sum_const, nsmul_eq_mul, mul_one, List.map_nil, List.prod_nil]
    exact_mod_cast (Finset.card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _))
  | cons e es ih =>
    cases q with
    | zero =>
      have hz : firstTreeHistoryNormSum (e::es) b w C = 0 := by
        unfold firstTreeHistoryNormSum compatibleContractionHistories
        simp only [Finset.sum_filter]
        exact Finset.sum_eq_zero fun h _ => h.elim
      rw [hz]
      exact List.prod_nonneg (by
        intro x hx
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
        exact firstTreeEdgeWeight_nonneg e b w C)
    | succ q =>
      rw [firstTreeHistoryNormSum_cons]
      simp only [List.map_cons, List.prod_cons]
      calc
        _ ≤ ∑ i, ∑ j,
            (if s(b i,w j) = s(e.1.1,e.1.2) then ‖C i j‖ else 0) *
              (es.map fun e => firstTreeEdgeWeight e b w C).prod := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_left _ (by split_ifs <;> positivity)
          apply (ih _ _ _).trans
          clear ih
          induction es with
          | nil => simp
          | cons a es hes =>
            simp only [List.map_cons, List.prod_cons]
            exact mul_le_mul
              (firstTreeEdgeWeight_submatrix_le a b w C
                (Fin.succAboveEmb i) (Fin.succAboveEmb j)) hes
              (List.prod_nonneg (by
                intro x hx
                obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
                exact firstTreeEdgeWeight_nonneg e _ _ _))
              (firstTreeEdgeWeight_nonneg a b w C)
        _ = _ := by simp only [← Finset.sum_mul, firstTreeEdgeWeight]

end TiltedIsing.Impl.RG
