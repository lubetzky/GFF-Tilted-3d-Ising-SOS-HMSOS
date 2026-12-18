-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSourceMarkedSupport
public import TiltedIsing.Impl.RG.FirstSourcesProductTaylor
import Mathlib.Tactic

/-! # Regrouping source occurrences by their physical edge multi-index

Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. Different occurrences of the same
physical source are added in the multi-index; they are not treated as
independent physical variables. The coefficients below retain all
exponential factorials, including the deleted constant at pure inputs.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- The physical edge multi-index of a finite list of Taylor allocations,
Theorem 5.13 [`thm:bulk-first-step`]. Repeated source edges retain their multiplicity. -/
noncomputable def firstBulkTaylorIndex {N : ℕ} (edge : Fin N → FirstSourceEdge)
    (n : Fin N → ℕ) : FirstBulkSourceMultiIndex :=
  ∑ j, Finsupp.single (edge j) (n j)

/-- Regrouping repeated edges preserves the total Taylor degree. -/
theorem firstBulkTaylorIndex_degree {N : ℕ} (edge : Fin N → FirstSourceEdge)
    (n : Fin N → ℕ) :
    firstBulkSourceDegree (firstBulkTaylorIndex edge n) = ∑ j, n j := by
  unfold firstBulkTaylorIndex firstBulkSourceDegree
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

/-- A positively marked edge must occur in the original finite list.
This is the algebraic support statement used in the proof of Theorem 5.13 [`thm:bulk-first-step`]. -/
theorem firstBulkTaylorIndex_support {N : ℕ} (edge : Fin N → FirstSourceEdge)
    (n : Fin N → ℕ) :
    (firstBulkTaylorIndex edge n).support ⊆ Finset.univ.image edge := by
  intro e he
  by_contra hn
  have hne : ∀ j, edge j ≠ e := by simpa using hn
  have hz : firstBulkTaylorIndex edge n e = 0 := by
    simp [firstBulkTaylorIndex,Finsupp.single_apply,hne]
  exact (Finsupp.mem_support_iff.mp he) hz

/-- The scalar allocation coefficient times its radius power is exactly
the product of the original positive exponential Taylor coefficients. -/
theorem firstBulkTaylorAllocation_radius {N : ℕ} (edge : Fin N → FirstSourceEdge)
    (pure : Fin N → Bool) (n : Fin N → ℕ) (ρ : ℝ) :
    firstSourceProductTaylorScalar pure n * ρ^firstBulkSourceDegree (firstBulkTaylorIndex edge n) =
      ∏ j, firstSource_expMajorant (pure j) ρ (n j) := by
  rw [firstBulkTaylorIndex_degree,← Finset.prod_pow_eq_pow_sum]
  unfold firstSourceProductTaylorScalar
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  unfold firstSource_expMajorant
  split_ifs <;> simp [div_eq_mul_inv,mul_comm]

/-- The literal Taylor coefficient after identifying repeated physical
edge variables. This is a sum over allocations, rather than a product
with repeated edges incorrectly regarded as independent variables. -/
noncomputable def firstBulkTaylorCoefficient {N : ℕ}
    (edge : Fin N → FirstSourceEdge) (pure : Fin N → Bool)
    (m : FirstBulkSourceMultiIndex) : ℝ :=
  ∑' n : {n : Fin N → ℕ // firstBulkTaylorIndex edge n = m},
    firstSourceProductTaylorScalar pure n.val

theorem firstBulkTaylorCoefficient_nonneg {N : ℕ}
    (edge : Fin N → FirstSourceEdge) (pure : Fin N → Bool)
    (m : FirstBulkSourceMultiIndex) : 0 ≤ firstBulkTaylorCoefficient edge pure m := by
  apply tsum_nonneg
  intro n
  exact Finset.prod_nonneg (fun j _ => firstSource_expMajorant_nonneg _ zero_le_one _)

/-- The absolute edge-multi-index Taylor sum is exactly the source's
positive envelope (the proof of Theorem 5.13 [`thm:bulk-first-step`]), at every nonnegative radius.
In particular each pure source retains its exponential-minus-one gain. -/
theorem firstBulkTaylorCoefficient_hasSum {N : ℕ}
    (edge : Fin N → FirstSourceEdge) (pure : Fin N → Bool)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    HasSum (fun m : FirstBulkSourceMultiIndex =>
      firstBulkTaylorCoefficient edge pure m * ρ^firstBulkSourceDegree m)
      (∏ j, if pure j then Real.exp ρ-1 else Real.exp ρ) := by
  have h := (firstSource_fin_product_hasSum N
    (fun j => firstSource_expMajorant (pure j) ρ)
    (fun j => if pure j then Real.exp ρ-1 else Real.exp ρ)
    (fun j => firstSource_expMajorant_norm_summable _ _ hρ)
    (fun j => firstSource_expMajorant_hasSum _ _)).2
  have hh := h.tsum_fiberwise (firstBulkTaylorIndex edge)
  convert hh using 1
  funext m
  change (∑' n : {n : Fin N → ℕ // firstBulkTaylorIndex edge n = m},
    firstSourceProductTaylorScalar pure n.val) * ρ^firstBulkSourceDegree m = _
  rw [← tsum_mul_right]
  apply tsum_congr
  intro n
  exact (congrArg (fun m => firstSourceProductTaylorScalar pure n.val *
    ρ^firstBulkSourceDegree m) n.property).symm.trans
      (firstBulkTaylorAllocation_radius edge pure n.val ρ)

/-- The positive Taylor envelope is finite; no totalized infinite sum
is used to assert absolute convergence. -/
theorem firstBulkTaylorCoefficient_absolute_summable {N : ℕ}
    (edge : Fin N → FirstSourceEdge) (pure : Fin N → Bool)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Summable (fun m : FirstBulkSourceMultiIndex =>
      ‖firstBulkTaylorCoefficient edge pure m‖ * ρ^firstBulkSourceDegree m) := by
  simpa only [Real.norm_eq_abs,abs_of_nonneg (firstBulkTaylorCoefficient_nonneg edge pure _)]
    using (firstBulkTaylorCoefficient_hasSum edge pure ρ hρ).summable

end TiltedIsing.Impl.RG
