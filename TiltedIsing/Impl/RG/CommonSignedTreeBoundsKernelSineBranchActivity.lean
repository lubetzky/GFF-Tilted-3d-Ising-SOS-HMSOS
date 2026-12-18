-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchUnits

import Mathlib.Tactic

/-! # Canonical branching count on complete-label activities -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The dimensionless activity is exactly the positive sum of complete
label slices with their engineering weight and field factorial. -/
theorem wickSineLabelActivity_eq_degreeWeights_of_nonneg
    (b s : ℝ) (A : (f : ℕ) → (Fin f → JetLeg) → ℝ)
    (hb : 0 < b) (hs : 0 < s) (hA : ∀ f l, 0 ≤ A f l) :
    wickSineLabelActivity b s A =
      ∑' k : ℕ, ENNReal.ofReal (sineBranchDegreeWeight b s (k + 2) * ∑ l, A (k + 2) l) := by
  unfold wickSineLabelActivity
  apply tsum_congr
  intro k
  rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => hA _ l)]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < ((k + 2).factorial : ℝ))]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  simp only [sineBranchDegreeWeight, Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv]

/-- Sum the canonical colors, retained selections and assignments for
one fixed tuple of child activities. Any disjoint positive child
label slices are admissible, including the two separately charged
sine slope addresses. -/
theorem sineBranch_count_le_of_labelActivities {r : ℕ} (hr : 2 ≤ r)
    (a τ lam b s : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hb : 0 < b) (hs : 0 < s) (hreserve : a + 4 * τ ≤ 1)
    (A : (i : Fin r) → (f : ℕ) → (Fin f → JetLeg) → ℝ)
    (hA : ∀ i f l, 0 ≤ A i f l) (hfinite : ∀ i, wickSineLabelActivity b s (A i) < ⊤) :
    let F (d : JetKernelOneStepColorDatum r) :=
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        sineBranchDegreeWeight b s (d.degree i + 2) * A i (d.degree i + 2) l else 0
    (∑' d, ENNReal.ofReal (sineBranchWeight d a τ lam * F d)) ≤
      ENNReal.ofReal (4 / ((r : ℝ) * (r - 1 : ℕ)) * lam ^ (r - 1) * (1 / 2 : ℝ) ^ r) *
        ∏ i, wickSineLabelActivity b s (A i) := by
  intro F
  let W i (f : ℕ) l := sineBranchDegreeWeight b s f * A i f l
  let M (i : Fin r) (k : ℕ) := ∑ l, W i (k + 2) l
  have hW i f l : 0 ≤ W i f l := by
    exact mul_nonneg (by unfold sineBranchDegreeWeight; positivity) (hA i f l)
  have hM i k : 0 ≤ M i k := Finset.sum_nonneg (fun l _ => hW i _ l)
  have ht i : (∑' k, ENNReal.ofReal (M i k)) = wickSineLabelActivity b s (A i) := by
    rw [wickSineLabelActivity_eq_degreeWeights_of_nonneg b s (A i) hb hs (hA i)]
    apply tsum_congr
    intro k
    dsimp only [M, W]
    rw [Finset.mul_sum]
  have hMs i : Summable (M i) := by
    have h := ENNReal.summable_toReal (ne_of_lt ((ht i).symm ▸ hfinite i))
    exact h.congr (fun k => ENNReal.toReal_ofReal (hM i k))
  have hMt i : ENNReal.ofReal (∑' k, M i k) = wickSineLabelActivity b s (A i) :=
    (ENNReal.ofReal_tsum_of_nonneg (hM i) (hMs i)).trans (ht i)
  have hF d : 0 ≤ F d := Finset.prod_nonneg (fun i _ =>
    Finset.sum_nonneg (fun l _ => by
      change 0 ≤ if _ then W i _ l else 0
      split_ifs <;> first | exact hW i _ l | exact le_rfl))
  refine (sineBranchWeight_tsum_le_of_partition hr a τ lam ha hτ hlam hreserve M hM hMs F hF
    (fun d e S => sineBranch_color_partition d e S (fun i => W i (d i + 2))
      (fun i l => hW i _ l))).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun i _ => tsum_nonneg (hM i))]
  simp only [hMt]

end TiltedIsing.Impl.RG.Packet3
