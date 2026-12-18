-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumTaggedAllocation

import Mathlib.Tactic
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover

/-! # Counting inherited vacuum activities on all ordered allocations -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- Sum the inherited scalar allocation series with one marked child
and an optional tagged child. Only empty allocations other than those
two selected children pay ordinary smallness. The activity of the
marked child and, in the tagged case, the activity of the tagged child
remain factors of the answer even when they vanish. -/
theorem inheritedVacuumSeries_le_of_childActivities
    (e : SourceWord) {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : lam * δ ≤ 1) (G q variation : ENNReal) (tag : Bool)
    (B : ∀ r, (Fin e.length → Fin (r + 1)) → Fin (r + 1) → Bool → Fin (r + 1) → ENNReal)
    (hB : ∀ r owner k flag i,
      B r owner k flag i ≤ (if i = k then variation else 1) *
        (if flag then q else if i ≠ k ∧ (subword e owner i).length = 0 then ENNReal.ofReal δ else 1) *
        G ^ (subword e owner i).length) :
    let W (r : ℕ) (owner : Fin e.length → Fin (r + 1)) :=
      ENNReal.ofReal ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)) *
        ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r)
    (∑' r : ℕ, ∑ owner, ∑ k, W r owner *
      (if tag then ∑ p, ∏ i, B r owner k (i == p) i else ∏ i, B r owner k false i)) ≤
      G ^ e.length * ((if tag then q else 1) * variation *
        (ENNReal.ofReal ((max 1 lam) ^ (e.length + 1)) *
          ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ (e.length + 2) * (1 / 2 : ℝ) ^ r))) := by
  intro W
  let T := if tag then q else 1
  let count (r : ℕ) (owner : Fin e.length → Fin (r + 1)) (k p : Fin (r + 1)) :=
    (Finset.univ.filter fun i => i ≠ k ∧ i ≠ p ∧ (subword e owner i).length = 0).card
  let allocation (r : ℕ) (owner : Fin e.length → Fin (r + 1)) :=
    (e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)
  have hpoint (r : ℕ) (owner : Fin e.length → Fin (r + 1)) (k : Fin (r + 1)) :
      (if tag then ∑ p, ∏ i, B r owner k (i == p) i else ∏ i, B r owner k false i) ≤
      G ^ e.length * (T * variation * ∑ p, ENNReal.ofReal (δ ^ count r owner k p)) := by
    let price (p i : Fin (r + 1)) :=
      (if i = k then variation else 1) * (if i = p then T else 1) *
        (if i ≠ k ∧ i ≠ p ∧ (subword e owner i).length = 0 then ENNReal.ofReal δ else 1) *
          G ^ (subword e owner i).length
    have hp (p : Fin (r + 1)) : (∏ i, price p i) =
        G ^ e.length * (T * variation * ENNReal.ofReal (δ ^ count r owner k p)) := by
      unfold price count
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, item5_sum_subword_length,
        Fintype.prod_ite_eq']
      rw [← Finset.prod_filter, Finset.prod_const, ENNReal.ofReal_pow hδ]
      ac_rfl
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [← hp]
    cases htag : tag
    · simp only [Bool.false_eq_true, ite_false]
      refine (Finset.prod_le_prod (g := price k) fun i _ => (hB r owner k false i).trans_eq ?_).trans
        (Finset.single_le_sum (f := fun p => ∏ i, price p i) (fun _ _ => zero_le) (Finset.mem_univ k))
      simp [price, T, htag]
    · simp only [ite_true]
      apply Finset.sum_le_sum
      intro p _
      apply Finset.prod_le_prod
      intro i _
      refine (hB r owner k (i == p) i).trans_eq ?_
      by_cases hi : i = p
      · subst i
        simp [price, T, htag]
      · simp [price, hi, beq_eq_false_iff_ne.mpr hi]
  have ha r owner : 0 ≤ allocation r owner := by unfold allocation; positivity
  have hseries := item5_vacuumTaggedAllocation_series_le_of_smallness e hlam hδ hδ₁ hsmall T variation
  refine le_trans ?_ (mul_le_mul_right hseries (G ^ e.length))
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro r
  let f k p (owner : Fin e.length → Fin (r + 1)) :=
    allocation r owner * δ ^ count r owner k p
  let K := (1 / 2 : ℝ) ^ r * lam ^ r
  have hK : 0 ≤ K := by unfold K; positivity
  have hf k p owner : 0 ≤ f k p owner := mul_nonneg (ha r owner) (pow_nonneg hδ _)
  have hnumeric : ENNReal.ofReal (K * ∑ k, ∑ p, ∑ owner, f k p owner) =
      ∑ owner, ∑ k, ∑ p, W r owner * ENNReal.ofReal (δ ^ count r owner k p) := by
    simp only [Finset.mul_sum]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg hK (hf _ _ _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hK (hf _ _ _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hK (hf _ _ _))]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro owner _
    apply Finset.sum_congr rfl
    intro p _
    unfold W
    rw [← ENNReal.ofReal_mul (ha r owner), ← ENNReal.ofReal_mul (mul_nonneg (ha r owner) (by positivity))]
    congr 1
    unfold K f
    ring
  change _ ≤ G ^ e.length * (T * variation * ENNReal.ofReal (K * ∑ k, ∑ p, ∑ owner, f k p owner))
  rw [hnumeric]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro owner _
  apply Finset.sum_le_sum
  intro k _
  refine (mul_le_mul_right (hpoint r owner k) (W r owner)).trans_eq ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
