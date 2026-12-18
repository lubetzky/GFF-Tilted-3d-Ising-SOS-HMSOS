-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepNormalization
public import TiltedIsing.Impl.RG.JetKernelOneStepSpatial
import Mathlib.Tactic

/-! # Infinite degree summation of the one-step counted majorants

 The summands retain the actual tree and
assignment cardinalities. This module completes their numerical and
infinite-degree summation, separately from the kernel-to-majorant bridge.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The complete fixed-input-degree branching majorant, including
all occurrence selections, actual Wick trees, assignments, and `1/s!`.
The scale change contributes the leading four. -/
@[expose] noncomputable def jetKernelOneStepCountedBranching {s : ℕ}
    (f : Fin s → ℕ) (a τ lam : ℝ) : ℝ :=
  (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
    (∑ e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1)),
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
        ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i))

/-- Absolute convergence and the product bound for the complete
counted branching majorant over all input degrees.

`A i f` is the nonnegative dimensionless mass of
input `i` in complete degree `f`; `hA` and `hAs` are its norm properties.
 The conclusion
includes convergence, so a divergent sum cannot be assigned value zero.
This is the full counted majorant, not the norm of the kernel operator. -/
theorem jetKernelOneStep_counted_branching_norm {s : ℕ}
    (hs : 2 ≤ s) (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1) (A : Fin s → ℕ → ℝ)
    (hA : ∀ i f, 0 ≤ A i f) (hAs : ∀ i, Summable (A i)) :
    Summable (fun f : Fin s → ℕ =>
      jetKernelOneStepCountedBranching f a τ lam * ∏ i, A i (f i)) ∧
    (∑' f : Fin s → ℕ, jetKernelOneStepCountedBranching f a τ lam * ∏ i, A i (f i)) ≤
      (4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s) *
        ∏ i, ∑' f, A i f := by
  let C := 4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hprod := jetKernelOneStep_dependent_product_rows A (fun i => ∑' f, A i f)
    hA hAs (fun _ => le_rfl)
  have hnonneg (f : Fin s → ℕ) : 0 ≤ jetKernelOneStepCountedBranching f a τ lam := by
    unfold jetKernelOneStepCountedBranching
    positivity
  have hbound (f : Fin s → ℕ) : jetKernelOneStepCountedBranching f a τ lam ≤ C :=
    jetKernelOneStep_counted_branching_reserve f hs a τ lam ha hτ hlam hreserve
  have hpoint (f : Fin s → ℕ) :
      jetKernelOneStepCountedBranching f a τ lam * ∏ i, A i (f i) ≤
        C * ∏ i, A i (f i) :=
    mul_le_mul_of_nonneg_right (hbound f) (Finset.prod_nonneg (fun i _ => hA i _))
  have hmajor := hprod.1.mul_left C
  have hsum := hmajor.of_nonneg_of_le
    (fun f => mul_nonneg (hnonneg f) (Finset.prod_nonneg (fun i _ => hA i _))) hpoint
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' f : Fin s → ℕ, C * ∏ i, A i (f i) := hsum.tsum_le_tsum hpoint hmajor
    _ = C * ∑' f : Fin s → ℕ, ∏ i, A i (f i) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod.2 hC

/-- The contracted single-input majorant, with two contracted fields
reserved and every larger contracted subset included. -/
@[expose] noncomputable def jetKernelOneStepCountedSelf (f : ℕ) (a τ : ℝ) : ℝ :=
  4 * ∑ c ∈ Finset.range (f + 1), ((f + 2).choose (c + 2) : ℝ) *
    a ^ (f - c) * τ ^ (c + 2)

/-- The self-contraction majorant sums over all degrees with exactly
`4 C_s τ²`, and the sum is absolutely convergent.

`A f` is the input mass in degree `f+2`. The standing
history choices supply `a+τ ≤ 0.8`; no contracted-output norm bound is
assumed. The conclusion is the summed scalar part for `s=1`. -/
theorem jetKernelOneStep_counted_self_norm (a τ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (hreserve : a + τ ≤ (4 / 5 : ℝ)) (A : ℕ → ℝ)
    (hA : ∀ f, 0 ≤ A f) (hAs : Summable A) :
    Summable (fun f => jetKernelOneStepCountedSelf f a τ * A f) ∧
      (∑' f, jetKernelOneStepCountedSelf f a τ * A f) ≤
        4 * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, A f := by
  let C := 4 * jetKernelOneStepSelfConstant * τ ^ 2
  have hnonneg (f : ℕ) : 0 ≤ jetKernelOneStepCountedSelf f a τ := by
    unfold jetKernelOneStepCountedSelf
    positivity
  have hbound (f : ℕ) : jetKernelOneStepCountedSelf f a τ ≤ C := by
    unfold jetKernelOneStepCountedSelf C
    calc
      _ ≤ 4 * (jetKernelOneStepSelfConstant * τ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (jetKernelOneStep_self_contraction_constant_bound f a τ ha hτ hreserve) (by norm_num)
      _ = _ := by ring
  have hpoint (f : ℕ) : jetKernelOneStepCountedSelf f a τ * A f ≤ C * A f :=
    mul_le_mul_of_nonneg_right (hbound f) (hA f)
  have hmajor := hAs.mul_left C
  have hsum := hmajor.of_nonneg_of_le (fun f => mul_nonneg (hnonneg f) (hA f)) hpoint
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' f, C * A f := hsum.tsum_le_tsum hpoint hmajor
    _ = _ := tsum_mul_left

end TiltedIsing.Impl.RG
