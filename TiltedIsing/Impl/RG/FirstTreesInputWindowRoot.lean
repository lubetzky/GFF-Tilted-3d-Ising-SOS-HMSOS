-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternRooting
import Mathlib.Tactic

/-! # Rooting the actual constant term at an input site

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Only the first input is required to lie in the window;
the remaining inputs range over the full plane. This stronger positive
majorant pays exactly one factor of the input volume.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Rooting at a site of the first input bounds the full unmarked tuple
series. All orders and original tuple labels remain in the sum. -/
theorem firstTreePatternTupleWeight_window_le {P X : Type*} [DecidableEq X]
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (window : Finset X) (hne : ∀ p, (support p).Nonempty) :
    (∑' r : ℕ, ∑' p : Fin (r+1) → P,
      if support (p 0) ⊆ window then
        firstTreePatternTupleWeight support activity k p / (r.factorial : ℝ≥0∞) else 0) ≤
      ∑ x ∈ window, firstTreePatternSeries support activity k x := by
  have hterm {r : ℕ} (p : Fin (r+1) → P) :
      (if support (p 0) ⊆ window then
        firstTreePatternTupleWeight support activity k p / (r.factorial : ℝ≥0∞) else 0) ≤
      ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        (∑ x ∈ window, firstTreePatternParentTerm
          (firstTreeLabelledParent T) support activity k x p) / (r.factorial : ℝ≥0∞) := by
    split_ifs with hw
    · simp only [firstTreePatternTupleWeight,div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro T hT
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ bot_le
      obtain ⟨x,hx⟩ := hne (p 0)
      exact firstTreePatternUnrootedTerm_le_roots _ support activity k window p
        ⟨x,hw hx,hx⟩
    · exact bot_le
  apply (ENNReal.tsum_le_tsum (fun r => ENNReal.tsum_le_tsum (fun p => hterm p))).trans_eq
  simp_rw [div_eq_mul_inv,Finset.sum_mul,
    Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  unfold firstTreePatternSeries
  simp_rw [div_eq_mul_inv,ENNReal.tsum_mul_right,tsum_fintype]
  conv_lhs =>
    arg 1
    ext r
    rw [Finset.sum_comm]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp only [Finset.sum_mul]

end TiltedIsing.Impl.RG
