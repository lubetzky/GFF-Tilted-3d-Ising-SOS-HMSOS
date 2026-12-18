-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberPatchBudget

/-! # Reference-independent support term of the first-fiber budget

See the proof of Lemma 2.15 [`lem:quotient-one-step`]; the proof of Proposition 3.23 [`prop:interface-first-fiber`]; the proof of Proposition 3.25 [`prop:interface-positive-budget`]. These are unconditional
support-count and support-energy estimates, not bounds for the actual
activities. Their constants and thresholds precede every quotient and reference.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- The source's `|W| 64^m` support count on an actual physical face patch.
The constant is independent of periods, offsets, and the reference height. -/
theorem interfaceFirstBudgetSupportCount (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S)) (m : ℕ) :
    ((interfaceFirstBudgetSupports Q S W).filter (fun D => D.card = m)).card ≤
      W.card * 64 ^ m := by
  let V := interfaceFirstBudgetColumnPatch Q S W
  have hsub : (↑((interfaceFirstBudgetSupports Q S W).filter
      (fun D => D.card = m)) : Set (Finset (TransverseQuotientSites Q))) ⊆
      quotientAllowedDefectSupports Q V m := by
    intro D hD
    obtain ⟨hD, hm⟩ := Finset.mem_filter.mp hD
    have hd := (mem_quotientBudgetSupports Q V D).mp
      (interfaceFirstBudgetSupports_subset_quotientBudgetSupports Q S W hD)
    exact ⟨hm, hd.2.1, hd.2.2, hd.1⟩
  have hfinite : (quotientAllowedDefectSupports Q V m).Finite := by
    apply V.powerset.finite_toSet.subset
    intro D hD
    exact Finset.mem_powerset.mpr hD.2.2.2
  have hcard := Set.ncard_le_ncard hsub hfinite
  rw [Set.ncard_coe_finset] at hcard
  exact hcard.trans ((quotientSupportCount Q V m).trans
    (Nat.mul_le_mul_right _ (interfaceFirstBudgetColumnPatch_card_le Q S W)))

private theorem sum_pow_succ_le_two_mul (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (n : ℕ) : ∑ m ∈ Finset.range n, q ^ (m + 1) ≤ 2 * q := by
  have hstrong : ∀ n : ℕ, ∑ m ∈ Finset.range n, q ^ (m + 1) ≤
      2 * q - 2 * q ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hp := pow_nonneg hq (n + 1)
      have hmul : 2 * q ^ (n + 1) * q ≤ q ^ (n + 1) := by
        nlinarith
      have hp2 : q ^ (n + 1 + 1) = q ^ (n + 1) * q := pow_succ q (n + 1)
      rw [hp2]
      nlinarith
  exact (hstrong n).trans (by have := pow_nonneg hq (n + 1); linarith)

/-- Absolute numerical bound for the quotient support-energy term. This
does not estimate the arrow contribution or replace any activity by a model. -/
theorem quotientSupportWeightSum_le_absolute (t : ℝ) (ht : 128 ≤ t)
    (Q : FiniteTransverseQuotient) (V : Finset (TransverseQuotientSites Q)) :
    quotientSupportWeightSum Q V t ≤ 128 * Real.exp (-t) * V.card := by
  have hexp : Real.exp (-t) ≤ (128 : ℝ)⁻¹ := by
    calc
      Real.exp (-t) ≤ Real.exp (-128) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 128)⁻¹ := Real.exp_neg _
      _ ≤ (128 : ℝ)⁻¹ := by
        apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
        linarith [Real.add_one_le_exp (128 : ℝ)]
  have hq : 64 * Real.exp (-t) ≤ 1 / 2 := by linarith
  have hterms : (∑ m ∈ Finset.range V.card,
      (64 : ℝ) ^ (m + 1) * Real.exp (-t * ((m + 1 : ℕ) : ℝ))) =
      ∑ m ∈ Finset.range V.card, (64 * Real.exp (-t)) ^ (m + 1) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hsum := sum_pow_succ_le_two_mul (64 * Real.exp (-t)) (by positivity) hq V.card
  calc
    quotientSupportWeightSum Q V t ≤ (V.card : ℝ) *
        ∑ m ∈ Finset.range V.card, (64 * Real.exp (-t)) ^ (m + 1) := by
          simpa only [hterms] using quotientSupportWeightSum_le_count Q V t
    _ ≤ (V.card : ℝ) * (2 * (64 * Real.exp (-t))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 128 * Real.exp (-t) * V.card := by ring

/-- The first-fiber support-energy sum has a threshold and constant chosen
before `Q`, `S` and `W`. This discharges the support term, not the activity
term, in the uniform-first-fiber dependency chain (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem interfaceFirstBudgetSupportWeight_uniform :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
        (W : Finset (QuotientReferenceFace Q S)),
      2 * (∑ D ∈ interfaceFirstBudgetSupports Q S W,
        Real.exp (-t * (D.card : ℝ))) ≤ C * Real.exp (-t) * W.card := by
  refine ⟨256, 128, by norm_num, ?_⟩
  intro t ht Q S W
  have hsum : (∑ D ∈ interfaceFirstBudgetSupports Q S W,
      Real.exp (-t * (D.card : ℝ))) ≤
      quotientSupportWeightSum Q (interfaceFirstBudgetColumnPatch Q S W) t := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (interfaceFirstBudgetSupports_subset_quotientBudgetSupports Q S W)
    intro D _ _
    exact Real.exp_nonneg _
  have hcard : ((interfaceFirstBudgetColumnPatch Q S W).card : ℝ) ≤ W.card := by
    exact_mod_cast interfaceFirstBudgetColumnPatch_card_le Q S W
  have hbound := (quotientSupportWeightSum_le_absolute t ht Q
    (interfaceFirstBudgetColumnPatch Q S W)).trans
      (mul_le_mul_of_nonneg_left hcard (by positivity))
  nlinarith

end
end TiltedIsing.Impl.Interface
