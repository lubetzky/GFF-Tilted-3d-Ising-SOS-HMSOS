-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepNormData
import Mathlib.Tactic

/-!
# Summing actual signed datum norms in the abstract rescaled carrier

 The datum record supplies primitive spatial
and Gram data, rather than an assumed output estimate. The external
weight is a parameter. The abstract datum enumeration is a retained
occurrence subset at each input, in the original complete word order.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {L X H : Type*} [AddCommGroup X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `f` are the complete input degrees; `E` is the
retained-degree subset (e.g. even nonconstant sectors); `hE` is its
structural inclusion in the complete degree box. Each selected original
occurrence subset has actual signed contraction data `D`. `mass` are
weighted input degree masses. The conclusion sums the actual signed
factorial-normalized norms, with exactly the counted branching factor.
It has no assumed kernel-to-majorant bound. -/
theorem jetKernelOneStep_abstract_degree_norm {s : ℕ} [Nonempty (Fin s)]
    (f : Fin s → ℕ) (E : Finset (Fin s → ℕ))
    (hE : E ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (mass : Fin s → ℝ) (hmass : ∀ i, 0 ≤ mass i)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (D : (e : {e // e ∈ E}) → JetKernelOneStepSelections f e.val →
      JetKernelOneStepNormData L X H f e.val mass lam) :
    (∑ e, ∑ S, (D e S).norm a τ) ≤
      jetKernelOneStepCountedBranching f a τ lam * ∏ i, mass i := by
  have hsel (e : {e // e ∈ E}) :
      (∑ S, (D e S).norm a τ) ≤
        (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, ((f i).choose (e.val i) : ℝ) * a ^ (e.val i) * τ ^ (f i - e.val i)) *
          ∏ i, mass i := by
    apply (Finset.sum_le_sum (fun S _ => (D e S).norm_le a τ ha hτ hlam)).trans_eq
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

/-- Abstract branching estimate: sum the norms of ACTUAL signed selected
contractions over every input degree and every retained occurrence datum.

`A i f` are input degree masses, so `∑' f, A i f` is
`N_h(V_i)` in the rescaled carrier. `E f` enumerates retained degrees and
`D f e S` is an actual normalized signed kernel with primitive Gram and
spatial data. `a` is the retained-leg normalization cost, `τ` is `τ_*`,
and `lam` is `λ_*`. `hreserve` is exactly the branching reserve.
The conclusion includes absolute convergence and the exact
`4/(s(s-1)) λ_*^(s-1) 2^(-s)` product bound. -/
theorem jetKernelOneStep_abstract_branching_norm {s : ℕ} [Nonempty (Fin s)]
    (hs : 2 ≤ s) (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1)
    (A : Fin s → ℕ → ℝ) (hA : ∀ i f, 0 ≤ A i f) (hAs : ∀ i, Summable (A i))
    (E : (Fin s → ℕ) → Finset (Fin s → ℕ))
    (hE : ∀ f, E f ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (D : (f : Fin s → ℕ) → (e : {e // e ∈ E f}) → JetKernelOneStepSelections f e.val →
      JetKernelOneStepNormData L X H f e.val (fun i => A i (f i)) lam) :
    Summable (fun f => ∑ e, ∑ S, (D f e S).norm a τ) ∧
    (∑' f, ∑ e, ∑ S, (D f e S).norm a τ) ≤
      (4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s) *
        ∏ i, ∑' f, A i f := by
  have hcount := jetKernelOneStep_counted_branching_norm hs a τ lam ha hτ hlam hreserve A hA hAs
  have hn (f) : 0 ≤ ∑ e, ∑ S, (D f e S).norm a τ :=
    Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun S _ => (D f e S).norm_nonneg a τ ha hτ))
  have hp (f) := jetKernelOneStep_abstract_degree_norm f (E f) (hE f)
    (fun i => A i (f i)) (fun i => hA i _) a τ lam ha hτ hlam (D f)
  have hout := hcount.1.of_nonneg_of_le hn hp
  exact ⟨hout, (hout.tsum_le_tsum hp hcount.1).trans hcount.2⟩

end TiltedIsing.Impl.RG
