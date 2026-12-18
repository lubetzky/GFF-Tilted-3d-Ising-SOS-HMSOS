-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepAbstractNorm
import Mathlib.Tactic

/-!
# The abstract datum bound with disjoint color sectors

 The color sector can depend on the retained
selection. Its masses are partitioned before counting selections, so
no number of color sectors is paid as a multiplicative loss.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {L X H : Type*} [AddCommGroup X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Each `D e S b` is actual signed contraction data
with primitive Gram and spatial assumptions. `hpartition` is the exact
disjoint identity for its input masses, not a norm bound for an output.
The conclusion sums every color sector before the retained-selection
count and has precisely the existing counted branching constant. -/
theorem jetKernelOneStep_color_degree_norm {s : ℕ} [Nonempty (Fin s)]
    (f : Fin s → ℕ) (E : Finset (Fin s → ℕ))
    (hE : E ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (mass : Fin s → ℝ) (hmass : ∀ i, 0 ≤ mass i)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (B : (e : {e // e ∈ E}) → JetKernelOneStepSelections f e.val → Type*)
    [hB : ∀ e S, Fintype (B e S)]
    (sectorMass : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) →
      B e S → Fin s → ℝ)
    (hpartition : ∀ e S, (∑ b, ∏ i, sectorMass e S b i) = ∏ i, mass i)
    (D : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) →
      (b : B e S) → JetKernelOneStepNormData L X H f e.val (sectorMass e S b) lam) :
    (∑ e, ∑ S, ∑ b, (D e S b).norm a τ) ≤
      jetKernelOneStepCountedBranching f a τ lam * ∏ i, mass i := by
  have hcolor (e : {e // e ∈ E}) (S : JetKernelOneStepSelections f e.val) :
      (∑ b, (D e S b).norm a τ) ≤
        (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, a ^ (e.val i) * τ ^ (f i - e.val i)) * ∏ i, mass i := by
    apply (Finset.sum_le_sum (fun b _ => (D e S b).norm_le a τ ha hτ hlam)).trans_eq
    rw [← Finset.mul_sum, hpartition]
  have hsel (e : {e // e ∈ E}) :
      (∑ S, ∑ b, (D e S b).norm a τ) ≤
        (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, ((f i).choose (e.val i) : ℝ) * a ^ (e.val i) * τ ^ (f i - e.val i)) *
          ∏ i, mass i := by
    apply (Finset.sum_le_sum (fun S _ => hcolor e S)).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      jetKernelOneStepSelections_card, Nat.cast_prod, Finset.prod_mul_distrib]
    ring
  calc
    _ ≤ ∑ e : {e // e ∈ E},
        (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, ((f i).choose (e.val i) : ℝ) * a ^ (e.val i) * τ ^ (f i - e.val i)) *
          ∏ i, mass i := Finset.sum_le_sum (fun e _ => hsel e)
    _ = (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
        (∑ e ∈ E,
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
            ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i)) *
          ∏ i, mass i := by
      rw [← Finset.sum_coe_sort E]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ _ := by
      unfold jetKernelOneStepCountedBranching
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun i _ => hmass i))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun e _ _ => by positivity)

/-- Each `D e S b` is actual signed contraction data
with primitive Gram and spatial assumptions. `hpartition` is the disjoint
subpartition bound for its input masses, not a norm bound for an output.
The conclusion sums every color sector before the retained-selection
count and has precisely the existing counted branching constant. -/
theorem jetKernelOneStep_color_degree_norm_of_partition_le {s : ℕ} [Nonempty (Fin s)]
    (f : Fin s → ℕ) (E : Finset (Fin s → ℕ))
    (hE : E ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (mass : Fin s → ℝ) (hmass : ∀ i, 0 ≤ mass i)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (B : (e : {e // e ∈ E}) → JetKernelOneStepSelections f e.val → Type*)
    [hB : ∀ e S, Fintype (B e S)]
    (sectorMass : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) →
      B e S → Fin s → ℝ)
    (hpartition : ∀ e S, (∑ b, ∏ i, sectorMass e S b i) ≤ ∏ i, mass i)
    (D : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) →
      (b : B e S) → JetKernelOneStepNormData L X H f e.val (sectorMass e S b) lam) :
    (∑ e, ∑ S, ∑ b, (D e S b).norm a τ) ≤
      jetKernelOneStepCountedBranching f a τ lam * ∏ i, mass i := by
  have hcolor (e : {e // e ∈ E}) (S : JetKernelOneStepSelections f e.val) :
      (∑ b, (D e S b).norm a τ) ≤
        (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, a ^ (e.val i) * τ ^ (f i - e.val i)) * ∏ i, mass i := by
    apply (Finset.sum_le_sum (fun b _ => (D e S b).norm_le a τ ha hτ hlam)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hpartition e S) (by positivity)
  have hsel (e : {e // e ∈ E}) :
      (∑ S, ∑ b, (D e S b).norm a τ) ≤
        (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, ((f i).choose (e.val i) : ℝ) * a ^ (e.val i) * τ ^ (f i - e.val i)) *
          ∏ i, mass i := by
    apply (Finset.sum_le_sum (fun S _ => hcolor e S)).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      jetKernelOneStepSelections_card, Nat.cast_prod, Finset.prod_mul_distrib]
    ring
  calc
    _ ≤ ∑ e : {e // e ∈ E},
        (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, ((f i).choose (e.val i) : ℝ) * a ^ (e.val i) * τ ^ (f i - e.val i)) *
          ∏ i, mass i := Finset.sum_le_sum (fun e _ => hsel e)
    _ = (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
        (∑ e ∈ E,
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
            ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i)) *
          ∏ i, mass i := by
      rw [← Finset.sum_coe_sort E]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ _ := by
      unfold jetKernelOneStepCountedBranching
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun i _ => hmass i))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun e _ _ => by positivity)

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_color_degree_norm`

```lean
theorem jetKernelOneStep_color_degree_norm {s: ℕ} [Nonempty (Fin s)]
 (f: Fin s → ℕ) (E: Finset (Fin s → ℕ))
 (hE: E ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
 (mass: Fin s → ℝ) (hmass: ∀ i, 0 ≤ mass i)
 (a τ lam: ℝ) (ha: 0 ≤ a) (hτ : 0 ≤ τ) (hlam: 0 ≤ lam)
 (B: (e: {e // e ∈ E}) → JetKernelOneStepSelections f e.val → Type*)
 [hB: ∀ e S, Fintype (B e S)]
 (sectorMass: (e: {e // e ∈ E}) → (S: JetKernelOneStepSelections f e.val) →
 B e S → Fin s → ℝ)
 (hpartition: ∀ e S, (∑ b, ∏ i, sectorMass e S b i) = ∏ i, mass i)
 (D: (e: {e // e ∈ E}) → (S: JetKernelOneStepSelections f e.val) →
 (b: B e S) → JetKernelOneStepNormData L X H f e.val (sectorMass e S b) lam):
 (∑ e, ∑ S, ∑ b, (D e S b).norm a τ) ≤
 jetKernelOneStepCountedBranching f a τ lam * ∏ i, mass i
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `jetKernelOneStep_color_degree_norm_of_partition_le`

```lean
theorem jetKernelOneStep_color_degree_norm_of_partition_le {s: ℕ} [Nonempty (Fin s)]
 (f: Fin s → ℕ) (E: Finset (Fin s → ℕ))
 (hE: E ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
 (mass: Fin s → ℝ) (hmass: ∀ i, 0 ≤ mass i)
 (a τ lam: ℝ) (ha: 0 ≤ a) (hτ : 0 ≤ τ) (hlam: 0 ≤ lam)
 (B: (e: {e // e ∈ E}) → JetKernelOneStepSelections f e.val → Type*)
 [hB: ∀ e S, Fintype (B e S)]
 (sectorMass: (e: {e // e ∈ E}) → (S: JetKernelOneStepSelections f e.val) →
 B e S → Fin s → ℝ)
 (hpartition: ∀ e S, (∑ b, ∏ i, sectorMass e S b i) ≤ ∏ i, mass i)
 (D: (e: {e // e ∈ E}) → (S: JetKernelOneStepSelections f e.val) →
 (b: B e S) → JetKernelOneStepNormData L X H f e.val (sectorMass e S b) lam):
 (∑ e, ∑ S, ∑ b, (D e S b).norm a τ) ≤
 jetKernelOneStepCountedBranching f a τ lam * ∏ i, mass i
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
