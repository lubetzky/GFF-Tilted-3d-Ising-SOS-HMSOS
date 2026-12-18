-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYFixedOrderArity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass
import Mathlib.Tactic

/-! # Absolute branching sums over the original fixed-word owner maps -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

private theorem countedBranching_arity_prefactor (r : ℕ) (lam : ℝ) :
    4 / (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
      lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2) =
    2 * ((lam / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) := by
  rw [show (1 / 2 : ℝ) ^ (r + 2) = (1 / 2 : ℝ) ^ (r + 1) * (1 / 2) from pow_succ _ (r + 1)]
  rw [div_pow, div_pow]
  simp only [one_pow, div_eq_mul_inv]
  ring

private theorem countedBranching_owner {m : ℕ} {a τ lam : ℝ}
    (hreserve : a + 4 * τ ≤ 1) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (r : ℕ) (o : Fin m → Fin (r + 2)) (A : Fin (r + 2) → ℕ → ℝ)
    (hA : ∀ i f, 0 ≤ A i f) (hAs : ∀ i, Summable (A i))
    (B : Fin (r + 2) → ℝ) (hCap : ∀ i, (∑' n, A i n) ≤ B i) :
    let row (f : Fin (r + 2) → ℕ) :=
      sourceAllocationFactor o * (jetKernelOneStepCountedBranching f a τ lam * ∏ i, A i (f i))
    let C := 4 / (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
      lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)
    Summable row ∧ (∑' f, row f) ≤ C * (sourceAllocationFactor o * ∏ i, B i) := by
  intro row C
  have h := jetKernelOneStep_counted_branching_norm (show 2 ≤ r + 2 by omega)
    a τ lam ha hτ hlam hreserve A hA hAs
  have he : (r + 2) - 1 = r + 1 := by omega
  rw [he] at h
  refine ⟨h.1.mul_left _, ?_⟩
  have hw := (sourceAllocationFactor_le_one o).1
  have hC : 0 ≤ C := by unfold C; positivity
  have hp := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => tsum_nonneg (hA i)) (fun i _ => hCap i)
  unfold row
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left
    (h.2.trans (mul_le_mul_of_nonneg_left hp hC)) hw).trans_eq (mul_left_comm _ _ _)

private theorem countedBranching_arity_join {m : ℕ} (hm : 0 < m) {lam u : ℝ}
    (hlam : 0 ≤ lam) (hu : 0 ≤ u) (hsmall : lam / 2 * u < 1) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (B : (r : ℕ) → (Fin m → Fin (r + 2)) → (Fin (r + 2) → ℕ) → ℝ)
    (hB : ∀ r o f, 0 ≤ B r o f) (hS : ∀ r o, Summable (B r o))
    (hCap : ∀ r o, (∑' f, B r o f) ≤
      (4 / (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
        lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) *
      (sourceAllocationFactor o *
        ∏ i, if i ∈ Finset.univ.image o then b (Fintype.card {j : Fin m // o j = i}) else u)) :
    Summable fun z : Σ r : ℕ, (Fin m → Fin (r + 2)) × (Fin (r + 2) → ℕ) =>
      B z.1 z.2.1 z.2.2 := by
  classical
  let Q (r : ℕ) := (Fin m → Fin (r + 2)) × (Fin (r + 2) → ℕ)
  let C (r : ℕ) := 4 / (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
    lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)
  have hRow (r : ℕ) : Summable fun z : Q r => B r z.1 z.2 :=
    (summable_prod_of_nonneg (fun z : Q r => hB r z.1 z.2)).mpr
      ⟨hS r, Summable.of_finite⟩
  have hBound (r : ℕ) : (∑' z : Q r, B r z.1 z.2) ≤
      C r * sourceRGFixedMarkAllocationRow 1 u b (r + 2) m := by
    rw [(hRow r).tsum_prod, tsum_fintype]
    unfold sourceRGFixedMarkAllocationRow
    simp only [one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ => ?_
    exact hCap r o
  have hArity : Summable fun r : ℕ => C r * sourceRGFixedMarkAllocationRow 1 u b (r + 2) m := by
    have h := (sourceRGFixedMarkAllocationRow_summable_arity_of_fixedOrder
      zero_lt_one hu hlam hsmall b hb hm).mul_left 2
    refine h.congr fun r => ?_
    exact (mul_assoc _ _ _).symm.trans
      (congrArg (fun t => t * sourceRGFixedMarkAllocationRow 1 u b (r + 2) m)
        (countedBranching_arity_prefactor r lam).symm)
  exact (summable_sigma_of_nonneg (fun z : Σ r, Q r => hB z.1 z.2.1 z.2.2)).mpr ⟨hRow,
    hArity.of_nonneg_of_le (fun r => tsum_nonneg (fun z : Q r => hB r z.1 z.2)) hBound⟩

/-- Sum the counted BBF block away from the individual degree and owner
indices at a fixed positive order. Only the unmarked daughter norm enters
the arity smallness guard. -/
theorem sourceRGFixedMark_countedBranching_summable_of_fixedOrder
    {m : ℕ} (hm : 0 < m) {a τ lam u : ℝ}
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (hreserve : a + 4 * τ ≤ 1)
    (hu : 0 ≤ u) (hsmall : lam / 2 * u < 1) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (A : (r : ℕ) → (Fin m → Fin (r + 2)) → Fin (r + 2) → ℕ → ℝ)
    (hA : ∀ r o i f, 0 ≤ A r o i f)
    (hAs : ∀ r o i, Summable (A r o i))
    (hCap : ∀ r o i, (∑' f, A r o i f) ≤
      if i ∈ Finset.univ.image o then b (Fintype.card {j : Fin m // o j = i}) else u) :
    Summable fun z : Σ r : ℕ, (Fin m → Fin (r + 2)) × (Fin (r + 2) → ℕ) =>
      sourceAllocationFactor z.2.1 *
        (jetKernelOneStepCountedBranching z.2.2 a τ lam * ∏ i, A z.1 z.2.1 i (z.2.2 i)) := by
  classical
  let w {r : ℕ} (o : Fin m → Fin (r + 2)) := sourceAllocationFactor o
  let B (r : ℕ) (o : Fin m → Fin (r + 2)) (f : Fin (r + 2) → ℕ) :=
    w o * (jetKernelOneStepCountedBranching f a τ lam * ∏ i, A r o i (f i))
  let C (r : ℕ) := (4 / (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
    lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
  have hB (r o f) : 0 ≤ B r o f := by
    unfold B
    apply mul_nonneg (sourceAllocationFactor_le_one o).1
    refine mul_nonneg (by unfold jetKernelOneStepCountedBranching; positivity)
      (Finset.prod_nonneg fun i _ => hA r o i (f i))
  have hinner (r : ℕ) (o : Fin m → Fin (r + 2)) :
      Summable (B r o) ∧ (∑' f, B r o f) ≤ C r *
        (w o * ∏ i, if i ∈ Finset.univ.image o then b (Fintype.card {j : Fin m // o j = i}) else u) :=
    countedBranching_owner hreserve ha hτ hlam r o (A r o) (hA r o) (hAs r o) _ (hCap r o)
  exact countedBranching_arity_join hm hlam hu hsmall b hb B hB
    (fun r o => (hinner r o).1) (fun r o => (hinner r o).2)

end TiltedIsing.Impl.RG
