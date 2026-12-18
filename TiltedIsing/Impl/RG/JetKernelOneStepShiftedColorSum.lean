-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorNorm
public import TiltedIsing.Impl.RG.JetKernelOneStepHistoryNorm
import Mathlib.Tactic

/-! # Complete input degrees indexed without their two compulsory fields

 The concrete norm's degree index is shifted by two.
The uniform counted reserve permits summation directly in that index.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {L X H : Type*} [AddCommGroup X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Branching datum summation at the concrete norm's input-degree
indices, with valid color subpartitions and exact constant. -/
theorem jetKernelOneStep_shifted_color_branching_norm {s : ℕ} [Nonempty (Fin s)]
    (hs : 2 ≤ s) (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1)
    (A : Fin s → ℕ → ℝ) (hA : ∀ i d, 0 ≤ A i d) (hAs : ∀ i, Summable (A i))
    (E : (Fin s → ℕ) → Finset (Fin s → ℕ))
    (hE : ∀ d, E d ⊆ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)))
    (B : (d : Fin s → ℕ) → (e : {e // e ∈ E d}) →
      JetKernelOneStepSelections (fun i => d i + 2) e.val → Type*)
    [hB : ∀ d e S, Fintype (B d e S)]
    (mass : (d : Fin s → ℕ) → (e : {e // e ∈ E d}) →
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) → B d e S → Fin s → ℝ)
    (hpartition : ∀ d e S, (∑ b, ∏ i, mass d e S b i) ≤ ∏ i, A i (d i))
    (D : (d : Fin s → ℕ) → (e : {e // e ∈ E d}) →
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) → (b : B d e S) →
      JetKernelOneStepNormData L X H (fun i => d i + 2) e.val (mass d e S b) lam) :
    Summable (fun d => ∑ e, ∑ S, ∑ b, (D d e S b).norm a τ) ∧
    (∑' d, ∑ e, ∑ S, ∑ b, (D d e S b).norm a τ) ≤
      (4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s) *
        ∏ i, ∑' d, A i d := by
  let C := 4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hprod := jetKernelOneStep_dependent_product_rows A (fun i => ∑' d, A i d)
    hA hAs (fun _ => le_rfl)
  have hn (d) : 0 ≤ ∑ e, ∑ S, ∑ b, (D d e S b).norm a τ :=
    Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun S _ =>
      Finset.sum_nonneg (fun b _ => (D d e S b).norm_nonneg a τ ha hτ)))
  have hp (d) : (∑ e, ∑ S, ∑ b, (D d e S b).norm a τ) ≤ C * ∏ i, A i (d i) := by
    apply (jetKernelOneStep_color_degree_norm_of_partition_le (fun i => d i + 2)
      (E d) (hE d) (fun i => A i (d i)) (fun i => hA i _) a τ lam ha hτ hlam
      (B d) (mass d) (hpartition d) (D d)).trans
    exact mul_le_mul_of_nonneg_right
      (jetKernelOneStep_counted_branching_reserve (fun i => d i + 2) hs a τ lam ha hτ hlam hreserve)
      (Finset.prod_nonneg (fun i _ => hA i _))
  have hmajor := hprod.1.mul_left C
  have hout := hmajor.of_nonneg_of_le hn hp
  refine ⟨hout, (hout.tsum_le_tsum hp hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hprod.2 hC

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_shifted_color_branching_norm`

```lean
theorem jetKernelOneStep_shifted_color_branching_norm {s: ℕ} [Nonempty (Fin s)]
 (hs: 2 ≤ s) (a τ lam: ℝ) (ha: 0 ≤ a) (hτ : 0 ≤ τ) (hlam: 0 ≤ lam)
 (hreserve: a + 4 * τ ≤ 1)
 (A: Fin s → ℕ → ℝ) (hA: ∀ i d, 0 ≤ A i d) (hAs: ∀ i, Summable (A i))
 (E: (Fin s → ℕ) → Finset (Fin s → ℕ))
 (hE: ∀ d, E d ⊆ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)))
 (B: (d: Fin s → ℕ) → (e: {e // e ∈ E d}) →
 JetKernelOneStepSelections (fun i => d i + 2) e.val → Type*)
 [hB: ∀ d e S, Fintype (B d e S)]
 (mass: (d: Fin s → ℕ) → (e: {e // e ∈ E d}) →
 (S: JetKernelOneStepSelections (fun i => d i + 2) e.val) → B d e S → Fin s → ℝ)
 (hpartition: ∀ d e S, (∑ b, ∏ i, mass d e S b i) ≤ ∏ i, A i (d i))
 (D: (d: Fin s → ℕ) → (e: {e // e ∈ E d}) →
 (S: JetKernelOneStepSelections (fun i => d i + 2) e.val) → (b: B d e S) →
 JetKernelOneStepNormData L X H (fun i => d i + 2) e.val (mass d e S b) lam):
 Summable (fun d => ∑ e, ∑ S, ∑ b, (D d e S b).norm a τ) ∧
 (∑' d, ∑ e, ∑ S, ∑ b, (D d e S b).norm a τ) ≤
 (4 / ((s: ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s) *
 ∏ i, ∑' d, A i d
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
