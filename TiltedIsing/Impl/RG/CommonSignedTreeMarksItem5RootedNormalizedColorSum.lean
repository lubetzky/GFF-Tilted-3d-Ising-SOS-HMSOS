-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchActivity

import Mathlib.Tactic

/-! # Canonical color counting on normalized occurrence envelopes -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The canonical color count applies directly to child label masses
that already include the incoming engineering, jet and source weights.
The input can be a slice of either a tagged or an untagged occurrence
envelope. A child with zero activity contributes zero throughout. -/
theorem item5_sineBranch_count_le_of_normalizedLabelMass {r : ℕ} (hr : 2 ≤ r)
    {a θ lam : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hlam : 0 ≤ lam) (hreserve : a + 4 * θ ≤ 1)
    (A : (i : Fin r) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (hfinite : ∀ i, (∑' n, ∑ l, A i n l) < ⊤) :
    (∑' d : JetKernelOneStepColorDatum r, ENNReal.ofReal (sineBranchWeight d a θ lam) *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A i (d.degree i) l else 0) ≤
      ENNReal.ofReal (4 / ((r : ℝ) * (r - 1 : ℕ)) * lam ^ (r - 1) * (1 / 2 : ℝ) ^ r) *
        ∏ i, ∑' n, ∑ l, A i n l := by
  let B i n l := (A i n l).toReal
  let M i n := ∑ l, B i n l
  let F (d : JetKernelOneStepColorDatum r) :=
    ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B i (d.degree i) l else 0
  have hA i n l : A i n l ≠ ⊤ :=
    ne_of_lt (((Finset.single_le_sum (f := A i n) (fun _ _ => zero_le) (Finset.mem_univ l)).trans
      (ENNReal.le_tsum (f := fun k => ∑ j, A i k j) n)).trans_lt (hfinite i))
  have hB i n l : 0 ≤ B i n l := ENNReal.toReal_nonneg
  have hM i n : 0 ≤ M i n := Finset.sum_nonneg fun l _ => hB i n l
  have hMmass i n : ENNReal.ofReal (M i n) = ∑ l, A i n l := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => hB i n l)]
    exact Finset.sum_congr rfl fun l _ => ENNReal.ofReal_toReal (hA i n l)
  have hMs i : Summable (M i) := by
    have hf : (∑' n, ENNReal.ofReal (M i n)) ≠ ⊤ := by
      simp only [hMmass]
      exact (hfinite i).ne
    exact (ENNReal.summable_toReal hf).congr (fun n => ENNReal.toReal_ofReal (hM i n))
  have hnonneg (d : JetKernelOneStepColorDatum r) (i : Fin r) (l : Fin (d.degree i + 2) → JetLeg) :
      0 ≤ (if jetKernelOneStepWordColorMask (d.color i) l then B i (d.degree i) l else 0) := by
    split <;> first | exact hB i _ l | exact le_rfl
  have hF d : 0 ≤ F d := Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun l _ => hnonneg d i l
  have hFw (d : JetKernelOneStepColorDatum r) :
      ENNReal.ofReal (sineBranchWeight d a θ lam * F d) =
        ENNReal.ofReal (sineBranchWeight d a θ lam) *
          ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A i (d.degree i) l else 0 := by
    rw [ENNReal.ofReal_mul (by unfold sineBranchWeight; positivity)]
    congr 1
    unfold F
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Finset.sum_nonneg fun l _ => hnonneg d i l)]
    apply Finset.prod_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => hnonneg d i l)]
    apply Finset.sum_congr rfl
    intro l _
    split_ifs
    · exact ENNReal.ofReal_toReal (hA i (d.degree i) l)
    · exact ENNReal.ofReal_zero
  simp_rw [← hFw]
  refine (sineBranchWeight_tsum_le_of_partition hr a θ lam ha hθ hlam hreserve M hM hMs F hF
    (fun d e S => sineBranch_color_partition d e S (fun i => B i (d i)) (fun i l => hB i _ l))).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun i _ => tsum_nonneg (hM i))]
  simp_rw [ENNReal.ofReal_tsum_of_nonneg (hM _) (hMs _), hMmass]

end TiltedIsing.Impl.RG.Packet3
