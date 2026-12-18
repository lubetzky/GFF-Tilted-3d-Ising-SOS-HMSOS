-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCanonicalEnvelope
import Mathlib.Tactic

/-! # A normal envelope for the contracted one-input data
 The two compulsory contracted occurrences
supply the tau-squared gain, independently of the propagator pencil.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Counted self-contraction bound for the common envelope, before
choosing any Gram representation or shell parameter. -/
theorem jetPropagatorMarkDatumEnvelope_self_degree_le
    (f : ℕ) (E : Finset ℕ) (hE : E ⊆ Finset.range (f + 1))
    (A a τ lam : ℝ) (hA : 0 ≤ A) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (B : (c : {c // c ∈ E}) →
      JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val) → Type*)
    [hB : ∀ c S, Fintype (B c S)]
    (mass : (c : {c // c ∈ E}) →
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) → B c S → ℝ)
    (hmass : ∀ c S b, 0 ≤ mass c S b)
    (hpartition : ∀ c S, (∑ b, mass c S b) ≤ A)
 :
    (∑ c, ∑ S, ∑ b, jetPropagatorMarkDatumEnvelope (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)
        (fun _ => mass c S b) a τ lam) ≤ jetKernelOneStepCountedSelf f a τ * A := by
  have hp (c : {c // c ∈ E}) :
      (∑ S, ∑ b, jetPropagatorMarkDatumEnvelope (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)
        (fun _ => mass c S b) a τ lam) ≤
        4 * ((f + 2).choose (c.val + 2) : ℝ) * a ^ (f - c.val) * τ ^ (c.val + 2) * A := by
    have hc : c.val ≤ f := Nat.le_of_lt_succ (Finset.mem_range.mp (hE c.property))
    have heq : f + 2 - (f - c.val) = c.val + 2 := by omega
    have hb (S) (b : B c S) :
        jetPropagatorMarkDatumEnvelope (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)
        (fun _ => mass c S b) a τ lam ≤ 4 * a ^ (f - c.val) * τ ^ (c.val + 2) * mass c S b := by
      unfold jetPropagatorMarkDatumEnvelope
      have ht : (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun _ : Fin 1 => f + 2 - (f - c.val))) : ℝ) ≤ 1 := by
        exact_mod_cast jetKernelOneStep_single_assignment_count
          (fun _ : Fin 1 => f + 2 - (f - c.val))
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one,
        div_one, Fin.prod_univ_one, heq] at ht ⊢
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht
          (mul_nonneg (mul_nonneg (pow_nonneg ha (f - c.val))
            (pow_nonneg hτ (c.val + 2))) (hmass c S b)))
        (by norm_num : (0 : ℝ) ≤ 4)
      convert hmul using 1 <;> ring
    have hcolor (S) : (∑ b, jetPropagatorMarkDatumEnvelope (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)
        (fun _ => mass c S b) a τ lam) ≤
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

/-- Absolute convergence of the common contracted one-input envelope,
with its exact tau-squared gain, in the shifted complete degree index. -/
theorem jetPropagatorMarkDatumEnvelope_self_family_le
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + τ ≤ (4 / 5 : ℝ))
    (A : ℕ → ℝ) (hA : ∀ f, 0 ≤ A f) (hAs : Summable A)
    (E : ℕ → Finset ℕ) (hE : ∀ f, E f ⊆ Finset.range (f + 1))
    (B : (f : ℕ) → (c : {c // c ∈ E f}) →
      JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val) → Type*)
    [hB : ∀ f c S, Fintype (B f c S)]
    (mass : (f : ℕ) → (c : {c // c ∈ E f}) →
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) →
      B f c S → ℝ)
    (hmass : ∀ f c S b, 0 ≤ mass f c S b)
    (hpartition : ∀ f c S, (∑ b, mass f c S b) ≤ A f)
 :
    Summable (fun f => ∑ c, ∑ S, ∑ b, jetPropagatorMarkDatumEnvelope (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)
      (fun _ => mass f c S b) a τ lam) ∧
    (∑' f, ∑ c, ∑ S, ∑ b, jetPropagatorMarkDatumEnvelope (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)
      (fun _ => mass f c S b) a τ lam) ≤
      4 * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, A f := by
  have hcount := jetKernelOneStep_counted_self_norm a τ ha hτ hreserve A hA hAs
  have hn (f) : 0 ≤ ∑ c, ∑ S, ∑ b,
      jetPropagatorMarkDatumEnvelope (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)
        (fun _ => mass f c S b) a τ lam := by
    apply Finset.sum_nonneg
    intro c _
    apply Finset.sum_nonneg
    intro S _
    apply Finset.sum_nonneg
    intro b _
    dsimp [jetPropagatorMarkDatumEnvelope]
    positivity [hmass f c S b]
  have hp (f) := jetPropagatorMarkDatumEnvelope_self_degree_le f (E f) (hE f)
    (A f) a τ lam (hA f) ha hτ hlam (B f) (mass f) (hmass f) (hpartition f)
  have hout := hcount.1.of_nonneg_of_le hn hp
  exact ⟨hout, (hout.tsum_le_tsum hp hcount.1).trans hcount.2⟩

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMarkDatumEnvelope_self_degree_le`

```lean
theorem jetPropagatorMarkDatumEnvelope_self_degree_le
 (f: ℕ) (E: Finset ℕ) (hE: E ⊆ Finset.range (f + 1))
 (A τ lam: ℝ) (hA: 0 ≤ A) (ha: 0 ≤ a) (hτ : 0 ≤ τ) (hlam: 0 ≤ lam)
 (B: (c: {c // c ∈ E}) →
 JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val) → Type*)
 [hB: ∀ c S, Fintype (B c S)]
 (mass: (c: {c // c ∈ E}) →
 (S: JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) → B c S → ℝ)
 (hmass: ∀ c S b, 0 ≤ mass c S b)
 (hpartition: ∀ c S, (∑ b, mass c S b) ≤ A)
 :
 (∑ c, ∑ S, ∑ b, jetPropagatorMarkDatumEnvelope (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)
 (fun _ => mass c S b) a τ lam) ≤ jetKernelOneStepCountedSelf f a τ * A
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMarkDatumEnvelope_self_family_le`

```lean
theorem jetPropagatorMarkDatumEnvelope_self_family_le
 (a τ lam: ℝ) (ha: 0 ≤ a) (hτ : 0 ≤ τ) (hlam: 0 ≤ lam)
 (hreserve: a + τ ≤ (4 / 5 : ℝ))
 (A: ℕ → ℝ) (hA: ∀ f, 0 ≤ A f) (hAs: Summable A)
 (E: ℕ → Finset ℕ) (hE: ∀ f, E f ⊆ Finset.range (f + 1))
 (B: (f: ℕ) → (c: {c // c ∈ E f}) →
 JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val) → Type*)
 [hB: ∀ f c S, Fintype (B f c S)]
 (mass: (f: ℕ) → (c: {c // c ∈ E f}) →
 (S: JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) →
 B f c S → ℝ)
 (hmass: ∀ f c S b, 0 ≤ mass f c S b)
 (hpartition: ∀ f c S, (∑ b, mass f c S b) ≤ A f)
 :
 Summable (fun f => ∑ c, ∑ S, ∑ b, jetPropagatorMarkDatumEnvelope (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)
 (fun _ => mass f c S b) a τ lam) ∧
 (∑' f, ∑ c, ∑ S, ∑ b, jetPropagatorMarkDatumEnvelope (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)
 (fun _ => mass f c S b) a τ lam) ≤
 4 * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, A f
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
