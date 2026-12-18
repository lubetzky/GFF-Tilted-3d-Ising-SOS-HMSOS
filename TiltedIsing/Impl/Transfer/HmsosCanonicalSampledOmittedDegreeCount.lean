-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFPositiveMass
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLinearChart
import Mathlib.Tactic

/-! # Degree loss in the absolute planar contraction count -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- The count retains a factor for each complete incoming leg, even
when that leg is contracted in the outgoing word. -/
theorem sampledOmitted_countedBranching_degreeFactor {k : ℕ}
    (f : Fin k → ℕ) (a t Λ : ℝ) :
    jetKernelOneStepCountedBranching f a t Λ =
      (4 / 5 : ℝ) ^ (∑ i, f i) *
        jetKernelOneStepCountedBranching f (5 / 4 * a) (5 / 4 * t) Λ := by
  unfold jetKernelOneStepCountedBranching
  conv_rhs => rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hsize (i : Fin k) : e i ≤ f i :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp he i))
  have factor (A B : ℝ) :
      (∏ i, ((f i).choose (e i) : ℝ) * A ^ (e i) * B ^ (f i - e i)) =
        (∏ i, ((f i).choose (e i) : ℝ)) * ∏ i, A ^ (e i) * B ^ (f i - e i) := by
    simp only [mul_assoc, Finset.prod_mul_distrib]
  rw [factor, factor, finiteVolumeBBF_selection_degree_reserve f e hsize a t]
  ring

/-- Scalar factor left after the degree choices, including the one-input
carry and self-contractions. -/
@[expose] noncomputable def sampledOmitted_countedArityFactor (k : ℕ) (Λ : ℝ) : ℝ :=
  if k = 1 then 4 else
    4 / ((k : ℝ) * (k - 1 : ℕ)) * Λ ^ (k - 1) * (1 / 2 : ℝ) ^ k

private theorem sampledOmitted_countedBranching_le_factor {k : ℕ} (hk : 0 < k)
    (f : Fin k → ℕ) {a t Λ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hΛ : 0 ≤ Λ)
    (hReserve : a + 4 * t ≤ 1) :
    jetKernelOneStepCountedBranching f a t Λ ≤ sampledOmitted_countedArityFactor k Λ := by
  by_cases h : k = 1
  · subst k
    have he : f = fun _ => f 0 := funext fun i => congrArg f (Subsingleton.elim i 0)
    rw [he, sampledOmitted_countedArityFactor, if_pos rfl]
    exact finiteVolumeBBF_countedSingle_le _ _ _ _ ha ht (by linarith)
  · rw [sampledOmitted_countedArityFactor, if_neg h]
    exact jetKernelOneStep_counted_branching_reserve f (by omega) a t Λ ha ht hΛ hReserve

/-- Applying the omitted-degree test before summing the child profiles
keeps the full geometric loss in the normalized branching estimate.
Each allocation is summed at its own input profile. -/
theorem sampledOmitted_countedBranching_le_of_profiles {k : ℕ} (hk : 0 < k)
    (d : ℕ) {a t Λ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hΛ : 0 ≤ Λ)
    (hReserve : (5 / 4 : ℝ) * a + 4 * ((5 / 4 : ℝ) * t) ≤ 1)
    {I : Type*} [Fintype I] (alloc : I → ℝ) (hAlloc : ∀ o, 0 ≤ alloc o)
    (profile : I → Fin k → ℕ → ℝ)
    (hn : ∀ o i f, 0 ≤ profile o i f) (hs : ∀ o i, Summable (profile o i))
    (row : (Fin k → ℕ) → ℝ) (hrow₀ : ∀ f, 0 ≤ row f)
    (hrow : ∀ f, row f ≤ if ∃ i, 2 * d < f i then
        jetKernelOneStepCountedBranching f a t Λ *
          (∑ o, alloc o * ∏ i, profile o i (f i)) else 0) :
    Summable row ∧
      (∑' f, row f) ≤ (4 / 5 : ℝ) ^ (2 * d + 1) *
        (sampledOmitted_countedArityFactor k Λ *
          ∑ o, alloc o * ∏ i, ∑' f, profile o i f) := by
  let factor := sampledOmitted_countedArityFactor k Λ
  have hF : 0 ≤ factor := by
    unfold factor sampledOmitted_countedArityFactor
    split_ifs <;> positivity
  let g (f : Fin k → ℕ) := ∑ o, alloc o * ∏ i, profile o i (f i)
  have hg₀ (f : Fin k → ℕ) : 0 ≤ g f :=
    Finset.sum_nonneg fun o _ => mul_nonneg (hAlloc o) (Finset.prod_nonneg fun i _ => hn o i (f i))
  have hProd (o : I) :=
    jetKernelOneStep_fintype_product_rows (profile o) (fun i => ∑' f, profile o i f)
      (hn o) (hs o) (fun _ => le_rfl)
  have hg : Summable g := summable_sum fun o _ => (hProd o).1.mul_left _
  let ε : ℝ := (4 / 5 : ℝ) ^ (2 * d + 1)
  have hε : 0 ≤ ε := pow_nonneg (by norm_num) _
  have hPoint (f : Fin k → ℕ) : row f ≤ (ε * factor) * g f := by
    apply (hrow f).trans
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      have hsum : 2 * d + 1 ≤ ∑ i, f i :=
        (Nat.succ_le_of_lt hi).trans (Finset.single_le_sum (fun b _ => Nat.zero_le (f b)) (Finset.mem_univ i))
      have hCount := sampledOmitted_countedBranching_le_factor hk f (by positivity : 0 ≤ (5 / 4 : ℝ) * a)
        (by positivity : 0 ≤ (5 / 4 : ℝ) * t) hΛ hReserve
      rw [sampledOmitted_countedBranching_degreeFactor]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hCount ?_ hε) (hg₀ f)
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum
      · unfold jetKernelOneStepCountedBranching
        positivity
    · exact mul_nonneg (mul_nonneg hε hF) (hg₀ f)
  have hSum := (hg.mul_left (ε * factor)).of_nonneg_of_le hrow₀ hPoint
  refine ⟨hSum, (hSum.tsum_le_tsum hPoint (hg.mul_left (ε * factor))).trans ?_⟩
  rw [tsum_mul_left, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hε
  apply mul_le_mul_of_nonneg_left _ hF
  unfold g
  rw [Summable.tsum_finsetSum (fun o _ => (hProd o).1.mul_left _)]
  exact Finset.sum_le_sum fun o _ => by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hProd o).2 (hAlloc o)

end TiltedIsing.Impl.Transfer

end
