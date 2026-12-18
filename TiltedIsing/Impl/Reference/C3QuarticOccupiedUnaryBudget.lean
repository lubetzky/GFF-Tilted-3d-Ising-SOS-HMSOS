-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBlockCount
import TiltedIsing.Impl.RG.JetKernelOneStepTreeAssignments
import TiltedIsing.Impl.RG.TruncatedExpectationTrees
import Mathlib.Analysis.Real.Sqrt
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Retained-subset budget at the unary C.3 vertex -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem assignedWickTrees_one_card_le (f : Fin 1 → ℕ) :
    Nat.card (JetKernelOneStepAssignedWickTrees f) ≤ 1 := by
  classical
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_le_one_iff_subsingleton.mpr
  constructor
  rintro ⟨T,a⟩ ⟨U,b⟩
  have emptyTree (S : {Q : Finset (ForestPair (Fin 1)) // Q ∈ wickSpanningTrees}) :
      S.val = ∅ := by
    have hCard := wickSpanningTrees_card S.property
    simp only [Fintype.card_fin] at hCard
    exact Finset.card_eq_zero.mp (by omega)
  have h : T = U := Subtype.ext ((emptyTree T).trans (emptyTree U).symm)
  subst U
  congr 1
  funext i
  apply Function.Embedding.ext
  intro k
  have hDegree : jetKernelOneStepWickDegree T.val i = 0 := by
    rw [emptyTree T]
    have hG : forestEdgeSetGraph (fun e : ForestPair (Fin 1) => e.1.1)
        (fun e => e.1.2) ∅ = ⊥ := by
      ext u v
      have huv : u = v := Subsingleton.elim _ _
      subst v
      simp
    rw [jetKernelOneStepWickDegree, hG]
    rw [SimpleGraph.degree_eq_zero]
    simp [SimpleGraph.IsIsolated]
  exact (Nat.not_lt_zero k.val (lt_of_lt_of_eq k.isLt hDegree)).elim

/-- With one occupied vertex there is no selected tree edge. The
retained subsets cost at most one factor of two per incoming slot,
and the complementary Gaussian pairs pay only the Gram factor. -/
theorem packet7C3_retainedSubsetBudget_one_le
    (f : Fin 1 → ℕ) (t : ℕ) (Γ : ℝ) (hΓ : 1 ≤ Γ) (η : ℝ≥0∞) :
    referenceUV_torusRetainedSubsetBudget f t Γ η ≤
      ENNReal.ofReal ((2 * Real.sqrt Γ)^(f 0)) := by
  classical
  let X := (i : Fin 1) → Finset (Fin (f i))
  let G := ENNReal.ofReal ((Real.sqrt Γ)^(f 0))
  have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
  have hSqrt : 1 ≤ Real.sqrt Γ := Real.one_le_sqrt.mpr hΓ
  unfold referenceUV_torusRetainedSubsetBudget
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.sub_zero, Fin.sum_univ_one]
  calc
    _ ≤ ∑ s ∈ (Finset.univ : Finset X).filter (fun s => (s 0).card = t), G := by
      refine Finset.sum_le_sum fun s _ => ?_
      have hCard := assignedWickTrees_one_card_le (fun i => f i - (s i).card)
      have hPower : Γ^((f 0 - (s 0).card)/2) ≤ (Real.sqrt Γ)^(f 0) := by
        calc
          _ = (Real.sqrt Γ)^(2*((f 0 - (s 0).card)/2)) := by
            rw [pow_mul, Real.sq_sqrt hΓ₀]
          _ ≤ _ := pow_le_pow_right₀ hSqrt (by omega)
      simpa only [G, one_mul] using mul_le_mul'
        (show (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (s i).card)) : ℝ≥0∞) ≤ 1
          by exact_mod_cast hCard) (ENNReal.ofReal_le_ofReal hPower)
    _ ≤ ∑ _ : X, G := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => zero_le)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, X, Fintype.card_pi,
        Fin.prod_univ_one, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [G]

end TiltedIsing.Impl.Reference
