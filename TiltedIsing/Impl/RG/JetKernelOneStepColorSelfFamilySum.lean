-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorNorm
public import TiltedIsing.Impl.RG.JetKernelOneStepHistoryNorm
import Mathlib.Tactic

/-! # One-input datum sums with the literal input mass family

 The one-input family is retained in the primitive record;
its sole value is used only when taking the product over `Fin 1`.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {L X H : Type*} [AddCommGroup X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The fixed-degree self-contraction estimate, summing disjoint colors
before counting retained occurrence subsets. -/
theorem jetKernelOneStep_color_self_degree_family_norm
    (f : ℕ) (E : Finset ℕ) (hE : E ⊆ Finset.range (f + 1))
    (A a τ lam : ℝ) (hA : 0 ≤ A) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (B : (c : {c // c ∈ E}) →
      JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val) → Type*)
    [hB : ∀ c S, Fintype (B c S)]
    (mass : (c : {c // c ∈ E}) →
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) → B c S → Fin 1 → ℝ)
    (hmass : ∀ c S b, 0 ≤ mass c S b 0)
    (hpartition : ∀ c S, (∑ b, mass c S b 0) ≤ A)
    (D : (c : {c // c ∈ E}) →
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) →
      (b : B c S) → JetKernelOneStepNormData L X H (fun _ : Fin 1 => f + 2)
        (fun _ => f - c.val) (mass c S b) lam) :
    (∑ c, ∑ S, ∑ b, (D c S b).norm a τ) ≤ jetKernelOneStepCountedSelf f a τ * A := by
  have hp (c : {c // c ∈ E}) :
      (∑ S, ∑ b, (D c S b).norm a τ) ≤
        4 * ((f + 2).choose (c.val + 2) : ℝ) * a ^ (f - c.val) * τ ^ (c.val + 2) * A := by
    have hc : c.val ≤ f := Nat.le_of_lt_succ (Finset.mem_range.mp (hE c.property))
    have heq : f + 2 - (f - c.val) = c.val + 2 := by omega
    have hb (S) (b : B c S) :
        (D c S b).norm a τ ≤ 4 * a ^ (f - c.val) * τ ^ (c.val + 2) * mass c S b 0 := by
      have hh := (D c S b).norm_le a τ ha hτ hlam
      have ht : (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun _ : Fin 1 => f + 2 - (f - c.val))) : ℝ) ≤ 1 := by
        exact_mod_cast jetKernelOneStep_single_assignment_count
          (fun _ : Fin 1 => f + 2 - (f - c.val))
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one,
        div_one, Fin.prod_univ_one, heq] at hh ht
      apply hh.trans
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht
          (mul_nonneg (mul_nonneg (pow_nonneg ha (f - c.val))
            (pow_nonneg hτ (c.val + 2))) (hmass c S b)))
        (by norm_num : (0 : ℝ) ≤ 4)
      convert hmul using 1 <;> ring
    have hcolor (S) : (∑ b, (D c S b).norm a τ) ≤
        4 * a ^ (f - c.val) * τ ^ (c.val + 2) * A := by
      apply (Finset.sum_le_sum (fun b _ => hb S b)).trans
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hpartition c S) (by positivity)
    apply (Finset.sum_le_sum (fun S _ => hcolor S)).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      jetKernelOneStepSelections_card, Fin.prod_univ_one]
    have hchoose : (f + 2).choose (f - c.val) = (f + 2).choose (c.val + 2) := by
      rw [← heq]
      exact (Nat.choose_symm (by omega)).symm
    rw [hchoose]
    ring
  calc
    _ ≤ ∑ c : {c // c ∈ E},
        4 * ((f + 2).choose (c.val + 2) : ℝ) * a ^ (f - c.val) * τ ^ (c.val + 2) * A :=
      Finset.sum_le_sum (fun c _ => hp c)
    _ = 4 * (∑ c ∈ E, ((f + 2).choose (c + 2) : ℝ) * a ^ (f - c) * τ ^ (c + 2)) * A := by
      rw [← Finset.sum_coe_sort E]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ _ := by
      unfold jetKernelOneStepCountedSelf
      apply mul_le_mul_of_nonneg_right _ hA
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun c _ _ => by positivity)

/-- The full contracted one-input datum sum with disjoint color
subpartitions. The two-field contraction reserve gives `4 Cs τ²`. -/
theorem jetKernelOneStep_color_self_family_norm
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + τ ≤ (4 / 5 : ℝ))
    (A : ℕ → ℝ) (hA : ∀ f, 0 ≤ A f) (hAs : Summable A)
    (E : ℕ → Finset ℕ) (hE : ∀ f, E f ⊆ Finset.range (f + 1))
    (B : (f : ℕ) → (c : {c // c ∈ E f}) →
      JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val) → Type*)
    [hB : ∀ f c S, Fintype (B f c S)]
    (mass : (f : ℕ) → (c : {c // c ∈ E f}) →
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) →
      B f c S → Fin 1 → ℝ)
    (hmass : ∀ f c S b, 0 ≤ mass f c S b 0)
    (hpartition : ∀ f c S, (∑ b, mass f c S b 0) ≤ A f)
    (D : (f : ℕ) → (c : {c // c ∈ E f}) →
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) →
      (b : B f c S) → JetKernelOneStepNormData L X H (fun _ : Fin 1 => f + 2)
        (fun _ => f - c.val) (mass f c S b) lam) :
    Summable (fun f => ∑ c, ∑ S, ∑ b, (D f c S b).norm a τ) ∧
    (∑' f, ∑ c, ∑ S, ∑ b, (D f c S b).norm a τ) ≤
      4 * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, A f := by
  have hcount := jetKernelOneStep_counted_self_norm a τ ha hτ hreserve A hA hAs
  have hn (f) : 0 ≤ ∑ c, ∑ S, ∑ b, (D f c S b).norm a τ :=
    Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun S _ =>
      Finset.sum_nonneg (fun b _ => (D f c S b).norm_nonneg a τ ha hτ)))
  have hp (f) := jetKernelOneStep_color_self_degree_family_norm f (E f) (hE f)
    (A f) a τ lam (hA f) ha hτ hlam (B f) (mass f) (hmass f) (hpartition f) (D f)
  have hout := hcount.1.of_nonneg_of_le hn hp
  exact ⟨hout, (hout.tsum_le_tsum hp hcount.1).trans hcount.2⟩

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_color_self_degree_family_norm`

```lean
theorem jetKernelOneStep_color_self_degree_family_norm
 (f: ℕ) (E: Finset ℕ) (hE: E ⊆ Finset.range (f + 1))
 (A τ lam: ℝ) (hA: 0 ≤ A) (ha: 0 ≤ a) (hτ : 0 ≤ τ) (hlam: 0 ≤ lam)
 (B: (c: {c // c ∈ E}) →
 JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val) → Type*)
 [hB: ∀ c S, Fintype (B c S)]
 (mass: (c: {c // c ∈ E}) →
 (S: JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) → B c S → Fin 1 → ℝ)
 (hmass: ∀ c S b, 0 ≤ mass c S b 0)
 (hpartition: ∀ c S, (∑ b, mass c S b 0) ≤ A)
 (D: (c: {c // c ∈ E}) →
 (S: JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) →
 (b: B c S) → JetKernelOneStepNormData L X H (fun _ : Fin 1 => f + 2)
 (fun _ => f - c.val) (mass c S b) lam):
 (∑ c, ∑ S, ∑ b, (D c S b).norm a τ) ≤ jetKernelOneStepCountedSelf f a τ * A
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `jetKernelOneStep_color_self_family_norm`

```lean
theorem jetKernelOneStep_color_self_family_norm
 (a τ lam: ℝ) (ha: 0 ≤ a) (hτ : 0 ≤ τ) (hlam: 0 ≤ lam)
 (hreserve: a + τ ≤ (4 / 5 : ℝ))
 (A: ℕ → ℝ) (hA: ∀ f, 0 ≤ A f) (hAs: Summable A)
 (E: ℕ → Finset ℕ) (hE: ∀ f, E f ⊆ Finset.range (f + 1))
 (B: (f: ℕ) → (c: {c // c ∈ E f}) →
 JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val) → Type*)
 [hB: ∀ f c S, Fintype (B f c S)]
 (mass: (f: ℕ) → (c: {c // c ∈ E f}) →
 (S: JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) →
 B f c S → Fin 1 → ℝ)
 (hmass: ∀ f c S b, 0 ≤ mass f c S b 0)
 (hpartition: ∀ f c S, (∑ b, mass f c S b 0) ≤ A f)
 (D: (f: ℕ) → (c: {c // c ∈ E f}) →
 (S: JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) →
 (b: B f c S) → JetKernelOneStepNormData L X H (fun _ : Fin 1 => f + 2)
 (fun _ => f - c.val) (mass f c S b) lam):
 Summable (fun f => ∑ c, ∑ S, ∑ b, (D f c S b).norm a τ) ∧
 (∑' f, ∑ c, ∑ S, ∑ b, (D f c S b).norm a τ) ≤
 4 * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, A f
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
