-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepAbstractNorm
import Mathlib.Tactic

/-! # The actual signed single-input contracted datum sum

 At a single child there is only the empty
Wick tree, with its unique empty assignment. Retained subsets are still
counted as subsets of occurrences, including repeated physical labels.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A single input has at most the empty tree with the empty assignment. -/
theorem jetKernelOneStep_single_assignment_count (c : Fin 1 → ℕ) :
    Nat.card (JetKernelOneStepAssignedWickTrees c) ≤ 1 := by
  have hempty (T : {S : Finset (ForestPair (Fin 1)) // S ∈ wickSpanningTrees}) :
      T.val = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e _
    exact (ne_of_lt e.property) (Subsingleton.elim _ _)
  have hdegree (T : {S : Finset (ForestPair (Fin 1)) // S ∈ wickSpanningTrees}) (i : Fin 1) :
      jetKernelOneStepWickDegree T.val i = 0 := by
    exact SimpleGraph.degree_eq_zero_of_subsingleton i
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_le_one_iff_subsingleton.mpr
  constructor
  rintro ⟨T, A⟩ ⟨T', A'⟩
  have hT : T = T' := Subtype.ext ((hempty T).trans (hempty T').symm)
  subst T'
  congr 1
  funext i
  apply Function.Embedding.ext
  intro j
  exact (Fin.elim0 (Fin.cast (hdegree T i) j))

variable {L X H : Type*} [AddCommGroup X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A degree `f+2` complete input has `c+2` contracted
fields and `f-c` retained fields; `E` is any subset of the contracted
range, so no uncontracted datum is included. The norm is the actual
signed normalized kernel from the primitive data, not a scalar majorant.
The conclusion sums all original retained occurrence subsets. -/
theorem jetKernelOneStep_abstract_self_degree_norm
    (f : ℕ) (E : Finset ℕ) (hE : E ⊆ Finset.range (f + 1))
    (mass a τ lam : ℝ) (hmass : 0 ≤ mass) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (D : (c : {c // c ∈ E}) →
      JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val) →
      JetKernelOneStepNormData L X H (fun _ : Fin 1 => f + 2)
        (fun _ => f - c.val) (fun _ => mass) lam) :
    (∑ c, ∑ S, (D c S).norm a τ) ≤ jetKernelOneStepCountedSelf f a τ * mass := by
  have hp (c : {c // c ∈ E}) :
      (∑ S, (D c S).norm a τ) ≤
        4 * ((f + 2).choose (c.val + 2) : ℝ) * a ^ (f - c.val) * τ ^ (c.val + 2) * mass := by
    have hc : c.val ≤ f := Nat.le_of_lt_succ (Finset.mem_range.mp (hE c.property))
    have heq : f + 2 - (f - c.val) = c.val + 2 := by omega
    have hn (S) := (D c S).norm_le a τ ha hτ hlam
    have hb (S) : (D c S).norm a τ ≤ 4 * a ^ (f - c.val) * τ ^ (c.val + 2) * mass := by
      have ht := jetKernelOneStep_single_assignment_count (fun _ : Fin 1 => f + 2 - (f - c.val))
      have ht' : (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun _ : Fin 1 => f + 2 - (f - c.val))) : ℝ) ≤ 1 := by exact_mod_cast ht
      have hh := hn S
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one,
        div_one, Fin.prod_univ_one, heq] at hh
      simp only [heq] at ht'
      apply hh.trans
      have hb := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht'
          (mul_nonneg (mul_nonneg (pow_nonneg ha (f - c.val))
            (pow_nonneg hτ (c.val + 2))) hmass))
        (by norm_num : (0 : ℝ) ≤ 4)
      convert hb using 1 <;> ring
    apply (Finset.sum_le_sum (fun S _ => hb S)).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      jetKernelOneStepSelections_card, Fin.prod_univ_one]
    have hchoose : (f + 2).choose (f - c.val) = (f + 2).choose (c.val + 2) := by
      rw [← heq]
      exact (Nat.choose_symm (by omega)).symm
    rw [hchoose]
    ring
  calc
    _ ≤ ∑ c : {c // c ∈ E},
        4 * ((f + 2).choose (c.val + 2) : ℝ) * a ^ (f - c.val) * τ ^ (c.val + 2) * mass :=
      Finset.sum_le_sum (fun c _ => hp c)
    _ = 4 * (∑ c ∈ E, ((f + 2).choose (c + 2) : ℝ) * a ^ (f - c) * τ ^ (c + 2)) * mass := by
      rw [← Finset.sum_coe_sort E]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ _ := by
      unfold jetKernelOneStepCountedSelf
      apply mul_le_mul_of_nonneg_right _ hmass
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun c _ _ => by positivity)

/-- Abstract contracted `s=1` estimate, including convergence and the
exact `4 C_s τ_*²` constant. Input degree masses and primitive spatial
data are the only analytic assumptions; there is no output norm premise.
The retained/contracted reserve `a+τ≤0.8` follows from the small-history
choices in -/
theorem jetKernelOneStep_abstract_self_norm
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + τ ≤ (4 / 5 : ℝ))
    (A : ℕ → ℝ) (hA : ∀ f, 0 ≤ A f) (hAs : Summable A)
    (E : ℕ → Finset ℕ) (hE : ∀ f, E f ⊆ Finset.range (f + 1))
    (D : (f : ℕ) → (c : {c // c ∈ E f}) →
      JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val) →
      JetKernelOneStepNormData L X H (fun _ : Fin 1 => f + 2)
        (fun _ => f - c.val) (fun _ => A f) lam) :
    Summable (fun f => ∑ c, ∑ S, (D f c S).norm a τ) ∧
    (∑' f, ∑ c, ∑ S, (D f c S).norm a τ) ≤
      4 * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, A f := by
  have hcount := jetKernelOneStep_counted_self_norm a τ ha hτ hreserve A hA hAs
  have hn (f) : 0 ≤ ∑ c, ∑ S, (D f c S).norm a τ :=
    Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun S _ => (D f c S).norm_nonneg a τ ha hτ))
  have hp (f) := jetKernelOneStep_abstract_self_degree_norm f (E f) (hE f)
    (A f) a τ lam (hA f) ha hτ hlam (D f)
  have hout := hcount.1.of_nonneg_of_le hn hp
  exact ⟨hout, (hout.tsum_le_tsum hp hcount.1).trans hcount.2⟩

end TiltedIsing.Impl.RG
