-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.GMT17PrintedFunctionalStep
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioChargeInverse
import Mathlib.Tactic

/-! # The charge basis change on individual printed trees -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Recover the single Majorana test before summing over whole trees.
The phase cancellation is pointwise in each packet and the matrix
inversion is finite. -/
private theorem printedTreeValue_eq_sum_inverseCharge (a : ℝ) (j d : ℕ)
    (s : ShellHistory j) (q : Probe (j + 1) (2 * (d + 1))) (τ : GN j d) :
    Functional.treeValue a j s d τ q =
      ∑ α : Fin (2 * (d + 1)) → Fin 4,
        (∏ i, chartMajoranaEntry (α i) (q.color i)) *
          ∑ γ : Fin (2 * (d + 1)) → Fin 4,
            Functional.treeValue a j s d τ
              (preparedParentChargeProbe (printedInverseChargeProbe q α) γ) := by
  classical
  let I := Fin (2 * (d + 1)) → Fin 4
  let v (γ : I) := Functional.treeValue a j s d τ ⟨γ, q.packet⟩
  have hm (γ δ : Fin 4) :
      (∑ α : Fin 4, chartMajoranaEntry α δ * chartMajoranaInverseEntry γ α) =
        if γ = δ then 1 else 0 := by
    have h := congrFun (congrFun chartMajoranaInverseEntry_mul.2 γ) δ
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_comm] using h
  simp only [printedInverseChargeProbe_treeValue, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs (γ : I) :
      (∑ α : I, (∏ i, chartMajoranaEntry (α i) (q.color i)) *
          ((∏ i, chartMajoranaInverseEntry (γ i) (α i)) * v γ)) =
        (∏ i, if γ i = q.color i then (1 : ℂ) else 0) * v γ := by
    simp_rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.sum_mul]
    rw [← Fintype.prod_sum (fun i α => chartMajoranaEntry α (q.color i) *
      chartMajoranaInverseEntry (γ i) α)]
    simp only [hm]
  change v q.color = ∑ γ : I, ∑ α : I, (∏ i, chartMajoranaEntry (α i) (q.color i)) *
    ((∏ i, chartMajoranaInverseEntry (γ i) (α i)) * v γ)
  simp only [hs]
  have he (γ : I) : (∏ i, if γ i = q.color i then (1 : ℂ) else 0) =
      if γ = q.color then 1 else 0 := by
    by_cases h : γ = q.color
    · simp [h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (f := fun i => if γ i = q.color i then (1 : ℂ) else 0)
        (Finset.mem_univ i) (ite_eq_right hi)
  simp only [he, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single q.color]
  · simp only [ite_true]
  · intro γ _ hγ
    exact ite_eq_right hγ
  · simp

/-- Summability on the summed charge probes implies summability on each
original Majorana probe. -/
theorem printedTreeValue_summable_of_chargeSums (a : ℝ) (j d : ℕ) (s : ShellHistory j)
    (hs : ∀ q : Probe (j + 1) (2 * (d + 1)), Summable fun τ : GN j d =>
      ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        Functional.treeValue a j s d τ (preparedParentChargeProbe q γ))
    (q : Probe (j + 1) (2 * (d + 1))) :
    Summable (fun τ : GN j d => Functional.treeValue a j s d τ q) := by
  classical
  have H := hasSum_sum (s := (Finset.univ : Finset (Fin (2 * (d + 1)) → Fin 4)))
    fun α _ => ((hs (printedInverseChargeProbe q α)).hasSum.mul_left
      (∏ i, chartMajoranaEntry (α i) (q.color i)))
  exact (H.congr_fun fun τ => printedTreeValue_eq_sum_inverseCharge a j d s q τ).summable

end TiltedIsing.Impl.Reference.GMT17Printed
