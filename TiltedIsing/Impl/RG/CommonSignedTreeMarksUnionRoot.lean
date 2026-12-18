-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternConvolution

/-! # Rooting the support series at one field or mark endpoint -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped Classical BigOperators ENNReal NNReal

/-- Bound the tree series pinned in the union of the child supports by
the series rooted at the first child with its exact rooted factorial.
Overlapping supports require no choice of a preferred owner. -/
theorem correctionUnionRoot_le_patternSeries
    {P X : Type*} (support : P → Finset X) (activity : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (hk : ∀ x y, k x y = k y x) (x : X) :
    (∑' r : ℕ, (∑' p : Fin (r+1) → P,
      if x ∈ Finset.univ.biUnion (support ∘ p)
        then firstTreePatternTupleWeight support activity k p else 0) /
      ((r+1).factorial : ℝ≥0∞)) ≤ firstTreePatternSeries support activity k x := by
  let leg (y : X) : ℝ≥0∞ := if y = x then 1 else 0
  have hr := firstTreePatternMarkedSeries_eq_convolution support activity k hk leg
  rw [tsum_eq_single x (fun y hy => by simp [leg, hy]), show leg x = 1 by simp [leg], mul_one] at hr
  rw [← hr]
  refine ENNReal.tsum_le_tsum fun r => ?_
  simp only [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  refine ENNReal.tsum_le_tsum fun p => ?_
  split_ifs with hx
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    change x ∈ support (p i) at hi
    have hinner : 1 ≤ ∑ y ∈ support (p i), leg y := by
      simpa only [leg, ite_true] using
        (Finset.single_le_sum (f := leg) (fun _ _ => bot_le) hi)
    have houter : 1 ≤ ∑ j : Fin (r+1), ∑ y ∈ support (p j), leg y :=
      hinner.trans (Finset.single_le_sum (f := fun j => ∑ y ∈ support (p j), leg y)
        (fun _ _ => bot_le) (Finset.mem_univ i))
    conv_lhs => rw [← mul_one (firstTreePatternTupleWeight support activity k p)]
    exact mul_le_mul_of_nonneg_left houter bot_le
  · exact bot_le

end TiltedIsing.Impl.RG.P188
