-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedColorSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedChildSlices

import Mathlib.Tactic

/-! # Inherited scalar mass over complete vacuum colors and histories -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- Reuse the vacuum color count on already normalized complete-label
arrays. The temporary real array restores the degree weight expected
by the counted vacuum theorem. -/
theorem vacuumColor_count_le_of_normalizedSlices {r : ℕ}
    {θ lam b s : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam) (hreserve : 4 * θ ≤ 1 / 2)
    (hb : 0 < b) (hs : 0 < s)
    (A : (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (hfinite : ∀ i, (∑' n, ∑ l, A i n l) < ⊤) :
    (∑' d : SourceRGVacuumColorDatum (r + 1),
      ENNReal.ofReal ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
        ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, θ ^ (d.degree i + 2)) *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A i (d.degree i) l else 0) ≤
      ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * ∏ i, ∑' n, ∑ l, A i n l := by
  let g n := sineBranchDegreeWeight b s n
  let B (i : Fin (r + 1)) (n : ℕ) (l : Fin n → JetLeg) :=
    if h : 2 ≤ n then (A i (n - 2) (l ∘ Fin.cast (Nat.sub_add_cancel h))).toReal / g n else 0
  have hg (n : ℕ) : 0 < g n := by unfold g sineBranchDegreeWeight; positivity
  have hB : ∀ i n l, 0 ≤ B i n l := by
    intro i n l
    unfold B
    split
    · exact div_nonneg ENNReal.toReal_nonneg (hg n).le
    · rfl
  have hA (i : Fin (r + 1)) (n : ℕ) (l : Fin (n + 2) → JetLeg) :
      ENNReal.ofReal (g (n + 2) * B i (n + 2) l) = A i n l := by
    have hfin := ((Finset.single_le_sum (f := A i n) (fun _ _ => zero_le)
      (Finset.mem_univ l)).trans (ENNReal.le_tsum (f := fun n => ∑ l, A i n l) n)).trans_lt (hfinite i)
    dsimp only [B]
    rw [dif_pos (by omega : 2 ≤ n + 2)]
    have hcast :
        ∀ (n' : ℕ) (h : n' + 2 = n + 2), A i n' (l ∘ Fin.cast h) = A i n l := by
      intro n' h
      have he : n' = n := by omega
      subst n'
      simp
    rw [hcast, mul_div_cancel₀ _ (hg (n + 2)).ne']
    exact ENNReal.ofReal_toReal hfin.ne
  have hactivity (i : Fin (r + 1)) : wickSineLabelActivity b s (B i) = ∑' n, ∑ l, A i n l := by
    rw [wickSineLabelActivity_eq_degreeWeights_of_nonneg b s (B i) hb hs (hB i)]
    apply tsum_congr
    intro n
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (hg _).le (hB i _ l))]
    exact Finset.sum_congr rfl fun l _ => hA i n l
  have h := item5_vacuumColor_count_le_of_labelActivities θ lam b s hθ hlam hreserve hb hs B hB
  simp_rw [show sineBranchDegreeWeight b s = g from rfl, hA, hactivity] at h
  exact h

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
