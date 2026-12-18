-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
import Mathlib.Tactic

/-! # Retained-field counting at one branching arity -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

/-- At a fixed complete degree tuple the retained selection count and
tree assignment count consume the binomial reserve. The colour sectors
are bounded by summing each vertex's word budget once (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_retainedCanonicalCount_le {k : ℕ} (hk : 2 ≤ k)
    (d : Fin k → ℕ) (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1)
    (W : (i : Fin k) → (Fin (d i + 2) → Bool) → ℝ≥0∞) :
    (∑ e : {e // e ∈ jetKernelOneStepRetainedBox d},
      ∑ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
        ∑ b : JetKernelOneStepColorFiber d e.val S,
          ENNReal.ofReal ((4 * lam ^ (k - 1) / (k.factorial : ℝ)) *
            (Nat.card (JetKernelOneStepAssignedWickTrees
              (fun i => d i + 2 - e.val i)) : ℝ) *
            (∏ i, a ^ e.val i * τ ^ (d i + 2 - e.val i))) *
          ∏ i, W i (b.val i)) ≤
      ENNReal.ofReal (4 / ((k : ℝ) * (k - 1 : ℕ)) * lam ^ (k - 1) *
        (1 / 2 : ℝ) ^ k) * ∏ i, ∑ b, W i b := by
  let E := jetKernelOneStepRetainedBox d
  let C := 4 * lam ^ (k - 1) / (k.factorial : ℝ)
  let A (e : Fin k → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
      ∏ i, a ^ e i * τ ^ (d i + 2 - e i)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hA (e) : 0 ≤ A e := by dsimp [A]; positivity
  let P := ∏ i, ∑ b, W i b
  have hcolor (e : {e // e ∈ E})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) :
      (∑ b : JetKernelOneStepColorFiber d e.val S, ∏ i, W i (b.val i)) ≤ P := by
    let f (b : (i : Fin k) → Fin (d i + 2) → Bool) := ∏ i, W i (b i)
    change (∑ b : JetKernelOneStepColorFiber d e.val S, f b.val) ≤ P
    refine (Finset.sum_le_sum_of_injOn (g := f) Subtype.val
      (fun _ _ _ _ h => Subtype.ext h) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => bot_le)).trans_eq ?_
    exact (Finset.prod_univ_sum (fun i => (Finset.univ : Finset (Fin (d i + 2) → Bool))) W).symm
  calc
    _ ≤ ∑ e : {e // e ∈ E},
          ENNReal.ofReal (C * A e.val) *
            ((Fintype.card (JetKernelOneStepSelections (fun i => d i + 2) e.val) : ℝ≥0∞) * P) := by
      apply Finset.sum_le_sum
      intro e _
      simp only [A, C, mul_assoc, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ bot_le
      exact (Finset.sum_le_sum fun S _ => hcolor e S).trans_eq (by simp [nsmul_eq_mul])
    _ = ENNReal.ofReal (C * ∑ e ∈ E,
          A e * ∏ i, ((d i + 2).choose (e i) : ℝ)) * P := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun e _ =>
        mul_nonneg hc (mul_nonneg (hA e) (by positivity))), Finset.sum_mul]
      rw [Finset.sum_subtype E (fun _ => Iff.rfl)]
      apply Finset.sum_congr rfl
      intro e _
      rw [jetKernelOneStepSelections_card, ← ENNReal.ofReal_natCast, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg hc (hA e.val))]
      congr 2
      push_cast
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply ENNReal.ofReal_le_ofReal
      have H := jetKernelOneStep_counted_branching_reserve (fun i => d i + 2)
        hk a τ lam ha hτ hlam hreserve
      convert H using 2
      apply Finset.sum_congr rfl
      intro e _
      simp only [A, Finset.prod_mul_distrib]
      ring

end TiltedIsing.Impl.Transfer
