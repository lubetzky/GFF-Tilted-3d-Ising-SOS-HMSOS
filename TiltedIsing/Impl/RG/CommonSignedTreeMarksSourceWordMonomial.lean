-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceWordRegroup

/-! # Evaluation of source monomials on ordered words -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped BigOperators

theorem counts_degree {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    (counts e).sum (fun _ k => k) = m := by
  change (↑(List.ofFn e) : Multiset CoefficientRgEdge).toFinsupp.sum (fun _ => id) = m
  rw [Multiset.toFinsupp_sum_eq]
  simp

theorem mem_counts_support {m : ℕ} (e : Fin m → CoefficientRgEdge) (i : Fin m) :
    e i ∈ (counts e).support := by
  rw [Finsupp.mem_support_iff]
  change (↑(List.ofFn e) : Multiset CoefficientRgEdge).count (e i) ≠ 0
  exact Multiset.count_ne_zero.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)

private theorem toFinsupp_ofFn {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    counts e = ∑ i, Finsupp.single (e i) 1 := by
  induction m with
  | zero => simp [counts]
  | succ m ih =>
    unfold counts
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change (({e 0} : Multiset CoefficientRgEdge) +
      ↑(List.ofFn fun i => e i.succ)).toFinsupp = _
    rw [Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, ← counts, ih]

/-- The monomial on a supported tuple evaluates as one factor per occurrence. -/
theorem sourceMonomial_counts_of_supported {F : Finset CoefficientRgEdge} {m : ℕ}
    (A : CoefficientRgFiniteSource F) (e : Fin m → F) :
    coefficientRgFirstStepSourceMonomial A (counts (Subtype.val ∘ e)) = ∏ i, A (e i) := by
  classical
  let v (b : CoefficientRgEdge) := if hb : b ∈ F then A ⟨b, hb⟩ else 0
  change (counts (Subtype.val ∘ e)).prod (fun b k => v b ^ k) = _
  rw [toFinsupp_ofFn, ← Finsupp.prod_finsetSum_index (fun b => pow_zero (v b))
    (fun b k l => pow_add (v b) k l)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finsupp.prod_single_index (h := fun b (k : ℕ) => v b ^ k) (pow_zero _), pow_one]
  simp [v]

/-- A monomial with any source edge outside the window vanishes on the window. -/
theorem sourceMonomial_eq_zero_of_unsupported {F : Finset CoefficientRgEdge}
    (A : CoefficientRgFiniteSource F) (μ : FirstBulkSourceMultiIndex)
    (hμ : ¬ μ.support ⊆ F) : coefficientRgFirstStepSourceMonomial A μ = 0 := by
  classical
  obtain ⟨b, hb, hbF⟩ := Finset.not_subset.mp hμ
  unfold coefficientRgFirstStepSourceMonomial
  exact Finset.prod_eq_zero hb (by simp [hbF, Finsupp.mem_support_iff.mp hb])

end TiltedIsing.Impl.RG.P188
