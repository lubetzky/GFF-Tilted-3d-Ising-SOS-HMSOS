-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumColorCount
public import TiltedIsing.Impl.RG.CommonSignedTreeStepLattice
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelMarks

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MarkedDegree
import Mathlib.Tactic

/-! # The degree reserve for covariance marks at a vacuum root -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The covariance summand of a complete vacuum mark has one choice per
tree line and one per ordered residual matrix position. -/
theorem item5_vacuumCovarianceMark_card {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (h : ChannelIx d.family) :
    Fintype.card (Fin h.1.val.toList.length ⊕
      (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))) =
      r + (vacuumPairs d - r) ^ 2 := by
  have ht : h.1.val.toList.length = r :=
    (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ht, pow_two]

/-- The vacuum tree-line and cofactor choices cost one quadratic polynomial
in the complete field degree, including a single child with no tree lines. -/
private theorem vacuumMarkCount_le {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) :
    r + (vacuumPairs d - r) ^ 2 ≤ (1 + ∑ i, (d.degree i + 2)) ^ 2 := by
  let q := vacuumPairs d
  have hdeg : (∑ i, (d.degree i + 2)) = q + q := d.sum_degree_eq
  have hmin : (∑ _i : Fin (r + 1), 2) ≤ ∑ i, (d.degree i + 2) :=
    Finset.sum_le_sum fun _ _ => Nat.le_add_left 2 _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmin
  have hmin' : (r + 1) * 2 ≤ q + q := hdeg ▸ hmin
  have hr : r ≤ q := by omega
  change r + (q - r) ^ 2 ≤ _
  rw [hdeg]
  have hq : q + q ^ 2 ≤ (q + 1) ^ 2 := by
    simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  exact (Nat.add_le_add hr (Nat.pow_le_pow_left (Nat.sub_le ..) 2)).trans
    (hq.trans (Nat.pow_le_pow_left (by omega) 2))

open Classical in
/-- Absorb all line and cofactor positions of an actual vacuum color
datum in its degree reserve. This leaves the same arity decay and
masked child activities as the unmarked vacuum color sum. -/
theorem item5_vacuumColor_markedCount_le_of_labelActivities :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r : ℕ} (θ lam b s : ℝ), 0 ≤ θ → 0 ≤ lam → 4 * θ ≤ 1 / 4 →
        0 < b → 0 < s →
        ∀ (A : (i : Fin (r + 1)) → (f : ℕ) → (Fin f → JetLeg) → ℝ),
        (∀ i f l, 0 ≤ A i f l) →
        let mass (i : Fin (r + 1)) (k : ℕ) (l : Fin (k + 2) → JetLeg) :=
          ENNReal.ofReal (sineBranchDegreeWeight b s (k + 2) * A i (k + 2) l)
        (∑' d : SourceRGVacuumColorDatum (r + 1),
          ENNReal.ofReal
            ((↑(r + (vacuumPairs d - r) ^ 2) : ℝ) *
              ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
                ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, θ ^ (d.degree i + 2))) *
          ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0) ≤
        ENNReal.ofReal (C * (lam ^ r * (1 / 2 : ℝ) ^ r)) * ∏ i, wickSineLabelActivity b s (A i) := by
  obtain ⟨C, hC, hpay⟩ := item4_polynomial_paid_by_degree_reserve 2
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨C, hC, ?_⟩
  intro r θ lam b s hθ hlam hreserve hb hs A hA mass
  let weight (ρ : ℝ) (d : SourceRGVacuumColorDatum (r + 1)) :=
    (Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
      ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, ρ ^ (d.degree i + 2)
  let L (d : SourceRGVacuumColorDatum (r + 1)) :=
    ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0
  have hw (d : SourceRGVacuumColorDatum (r + 1)) :
      weight θ d = weight (2 * θ) d * (1 / 2 : ℝ) ^ (∑ i, (d.degree i + 2)) := by
    have hp : (∏ i, θ ^ (d.degree i + 2)) =
        (∏ i, (2 * θ) ^ (d.degree i + 2)) * (1 / 2 : ℝ) ^ (∑ i, (d.degree i + 2)) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      simp_rw [← mul_pow, show (2 * θ) * (1 / 2) = θ by ring]
    simp only [weight, hp, mul_assoc]
  have hbound (d : SourceRGVacuumColorDatum (r + 1)) :
      (↑(r + (vacuumPairs d - r) ^ 2) : ℝ) * weight θ d ≤ C * weight (2 * θ) d := by
    let N := ∑ i, (d.degree i + 2)
    have hc : (↑(r + (vacuumPairs d - r) ^ 2) : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
      rw [add_comm (N : ℝ) 1]
      exact_mod_cast vacuumMarkCount_le d
    have hm := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1 / 2 : ℝ) ^ N)).trans
      (by simpa only [one_pow, mul_one] using hpay N)
    rw [hw]
    calc
      _ = ((↑(r + (vacuumPairs d - r) ^ 2) : ℝ) * (1 / 2 : ℝ) ^ N) * weight (2 * θ) d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (by unfold weight; positivity)
  have hcount := item5_vacuumColor_count_le_of_labelActivities (2 * θ) lam b s
    (by positivity) hlam (by linarith) hb hs A hA
  change (∑' d, ENNReal.ofReal ((↑(r + (vacuumPairs d - r) ^ 2) : ℝ) * weight θ d) * L d) ≤ _
  calc
    _ ≤ ∑' d, ENNReal.ofReal C * (ENNReal.ofReal (weight (2 * θ) d) * L d) := by
      apply ENNReal.tsum_le_tsum
      intro d
      rw [← mul_assoc (ENNReal.ofReal C), ← ENNReal.ofReal_mul hC.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbound d)) _
    _ = ENNReal.ofReal C * ∑' d, ENNReal.ofReal (weight (2 * θ) d) * L d :=
      ENNReal.tsum_mul_left
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hC.le, mul_assoc]
      exact mul_le_mul_right hcount _

end TiltedIsing.Impl.RG.Packet3
