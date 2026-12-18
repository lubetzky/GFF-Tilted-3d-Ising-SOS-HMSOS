-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepTaylorAllocation
import Mathlib.Tactic

/-! # Evaluation of physical edge Taylor coefficients

Theorem 5.13 [`thm:bulk-first-step`]. The regrouped coefficients evaluate to the original
product of exponential interaction factors and exponential-minus-one
free factors. All sums are absolutely convergent.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- The literal physical source monomial A^m, Theorem 5.13 [`thm:bulk-first-step`]. -/
noncomputable def firstBulkSourceMonomial (A : FirstSourceEdge → ℂ)
    (m : FirstBulkSourceMultiIndex) : ℂ := m.prod (fun e n => A e ^ n)

/-- The monomial weight on the physical source polydisc is the exact
radius power used in the source's absolute Taylor norm. -/
theorem firstBulkSourceMonomial_norm_le (A : FirstSourceEdge → ℂ)
    (m : FirstBulkSourceMultiIndex) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hA : ∀ e ∈ m.support, ‖A e‖ ≤ ρ) :
    ‖firstBulkSourceMonomial A m‖ ≤ ρ^firstBulkSourceDegree m := by
  unfold firstBulkSourceMonomial Finsupp.prod firstBulkSourceDegree Finsupp.sum
  rw [norm_prod,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun e _ => norm_nonneg _)
  intro e he
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hA e he) _

/-- Repeated occurrences of one physical edge multiply the same
variable; their exponents add. -/
theorem firstBulkSourceMonomial_allocation {N : ℕ}
    (edge : Fin N → FirstSourceEdge) (n : Fin N → ℕ) (A : FirstSourceEdge → ℂ) :
    firstBulkSourceMonomial A (firstBulkTaylorIndex edge n) = ∏ j, A (edge j)^n j := by
  unfold firstBulkSourceMonomial firstBulkTaylorIndex
  rw [← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp

/-- The allocation coefficient contains exactly the original reciprocal
factorial and the deletion of the pure-source constant. -/
theorem firstBulkTaylorAllocation_evaluate {N : ℕ}
    (edge : Fin N → FirstSourceEdge) (pure : Fin N → Bool)
    (n : Fin N → ℕ) (A : FirstSourceEdge → ℂ) :
    (firstSourceProductTaylorScalar pure n : ℂ) *
      firstBulkSourceMonomial A (firstBulkTaylorIndex edge n) =
        ∏ j, firstSource_expCoefficient (pure j) (A (edge j)) (n j) := by
  rw [firstBulkSourceMonomial_allocation,firstSourceProductTaylorScalar,
    Complex.ofReal_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  unfold firstSource_expMajorant firstSource_expCoefficient
  split_ifs <;> simp [div_eq_mul_inv,mul_comm]

/-- The allocation series is absolutely summable even before repeated
physical edges are identified. -/
theorem firstBulkTaylorAllocation_summable {N : ℕ}
    (pure : Fin N → Bool) : Summable (firstSourceProductTaylorScalar pure) := by
  exact (firstSource_fin_product_hasSum N
    (fun j => firstSource_expMajorant (pure j) 1)
    (fun j => if pure j then Real.exp 1-1 else Real.exp 1)
    (fun j => firstSource_expMajorant_norm_summable _ _ zero_le_one)
    (fun j => firstSource_expMajorant_hasSum _ _)).2.summable

/-- The real allocation coefficients and their complex values have the
same fiber sum. This is justified by absolute convergence. -/
theorem firstBulkTaylorCoefficient_complex {N : ℕ}
    (edge : Fin N → FirstSourceEdge) (pure : Fin N → Bool)
    (m : FirstBulkSourceMultiIndex) :
    (firstBulkTaylorCoefficient edge pure m : ℂ) =
      ∑' n : {n : Fin N → ℕ // firstBulkTaylorIndex edge n = m},
        (firstSourceProductTaylorScalar pure n.val : ℂ) := by
  exact Complex.ofRealCLM.map_tsum ((firstBulkTaylorAllocation_summable pure).subtype _)

/-- The physical edge Taylor series equals the original source product.
This identifies the coefficients with the actual source factors, rather
than defining a new function by a positive majorant. -/
theorem firstBulkTaylorCoefficient_evaluate_hasSum {N : ℕ}
    (edge : Fin N → FirstSourceEdge) (pure : Fin N → Bool)
    (A : FirstSourceEdge → ℂ) :
    HasSum (fun m : FirstBulkSourceMultiIndex =>
      (firstBulkTaylorCoefficient edge pure m : ℂ) * firstBulkSourceMonomial A m)
      (∏ j, if pure j then Complex.exp (A (edge j))-1 else Complex.exp (A (edge j))) := by
  have h := (firstSource_fin_product_hasSum N
    (fun j => firstSource_expCoefficient (pure j) (A (edge j)))
    (fun j => if pure j then Complex.exp (A (edge j))-1 else Complex.exp (A (edge j)))
    (fun j => firstSource_expCoefficient_norm_summable _ _)
    (fun j => firstSource_expCoefficient_hasSum _ _)).2
  have hh := h.tsum_fiberwise (firstBulkTaylorIndex edge)
  convert hh using 1
  funext m
  rw [firstBulkTaylorCoefficient_complex,← tsum_mul_right]
  apply tsum_congr
  intro n
  exact (congrArg (fun m => (firstSourceProductTaylorScalar pure n.val : ℂ) *
    firstBulkSourceMonomial A m) n.property).symm.trans
      (firstBulkTaylorAllocation_evaluate edge pure n.val A)

/-- A Taylor coefficient can only mark physical edges in the input
list. The conclusion applies to the regrouped coefficient itself. -/
theorem firstBulkTaylorCoefficient_support {N : ℕ}
    (edge : Fin N → FirstSourceEdge) (pure : Fin N → Bool)
    (m : FirstBulkSourceMultiIndex) (hm : firstBulkTaylorCoefficient edge pure m ≠ 0) :
    m.support ⊆ Finset.univ.image edge := by
  by_cases hn : ∃ n, firstBulkTaylorIndex edge n = m
  · obtain ⟨n,rfl⟩ := hn
    exact firstBulkTaylorIndex_support edge n
  · haveI : IsEmpty {n : Fin N → ℕ // firstBulkTaylorIndex edge n = m} :=
      ⟨fun n => hn ⟨n.val,n.property⟩⟩
    exact False.elim (hm (by simp [firstBulkTaylorCoefficient]))

/-- Source locations are contained in the original input edges before
the spatial traversal is built (the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem firstBulkTaylorCoefficient_markedSupport {N : ℕ}
    (edge : Fin N → FirstSourceEdge) (pure : Fin N → Bool)
    (m : FirstBulkSourceMultiIndex) (hm : firstBulkTaylorCoefficient edge pure m ≠ 0)
    (S : Finset FieldOccurrence) :
    firstBulkSourceMarkedSupport S m ⊆
      S ∪ Finset.univ.biUnion (fun j => firstBulkSourceEdgeOccurrences (edge j)) := by
  intro x hx
  rcases (mem_firstBulkSourceMarkedSupport x S m).mp hx with hx | ⟨e,he,hx⟩
  · exact Finset.mem_union_left _ hx
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp
      (firstBulkTaylorCoefficient_support edge pure m hm (Finsupp.mem_support_iff.mpr he))
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)

end TiltedIsing.Impl.RG
