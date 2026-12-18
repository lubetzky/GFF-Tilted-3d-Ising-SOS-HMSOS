-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedActivitySize
public import TiltedIsing.Impl.RG.MarkedActivityNumerics

/-!
# Rooted enhanced activities

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. This module applies the finite size summation to the
already defined activity universe and supremum. Coefficient estimates
are kept explicit in the helper names and hypotheses.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Filter Topology
open scoped NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- Apply the geometric-series argument to the actual rooted sum,
the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The numerical coefficient estimates and the count of
nonzero coefficients are explicit dependencies of this helper. -/
theorem markedRootActivity_le_of_coefficientBounds (n Θ₁ Θ₂ : ℕ+)
    (ct cf : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (A B C₀ ε ζ : ℝ) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hεζ : 4 * ε ≤ ζ)
    (hthinHalf : C₀ * Real.exp (-A / 2) ≤ 1 / 2)
    (hthinA : C₀ * Real.exp (-A / 2) ≤ Real.exp (-A / 3))
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hct : ∀ P ∈ markedActivityPatterns n Θ₁ Θ₂,
      (ct P : ℝ) ≤ Real.exp (-A * P.card))
    (hcf : ∀ P ∈ markedActivityPatterns n Θ₁ Θ₂,
      (cf P : ℝ) ≤ Real.exp (ε * P.card))
    (hfatSize : ∀ P ∈ markedActivityPatterns n Θ₁ Θ₂, cf P ≠ 0 → B ≤ P.card)
    (htcount : ∀ s : ℕ,
      (((markedActivityPatterns n Θ₁ Θ₂).filter (fun P =>
        v ∈ TorusPatterns.lozengePatternSupport P ∧ ct P ≠ 0 ∧ P.card = s)).card : ℝ) ≤ C₀ ^ s)
    (hfcount : ∀ s : ℕ,
      (((markedActivityPatterns n Θ₁ Θ₂).filter (fun P =>
        v ∈ TorusPatterns.lozengePatternSupport P ∧ cf P ≠ 0 ∧ P.card = s)).card : ℝ) ≤
          Real.exp (ε * s)) :
    (markedRootActivity n Θ₁ Θ₂ (markedEnhancedActivity ct cf A) ζ v : ℝ) ≤
      2 * Real.exp (-A / 3) + 4 * ζ⁻¹ * Real.exp (-ζ * B / 2) := by
  let S := (markedActivityPatterns n Θ₁ Θ₂).filter
    (fun P => v ∈ TorusPatterns.lozengePatternSupport P)
  let wt := fun P => (ct P : ℝ) * Real.exp (A * P.card / 2) * Real.exp (-ζ * P.card)
  let wf := fun P => (cf P : ℝ) * Real.exp (-ζ * P.card)
  have hwt (P) : wt P ≠ 0 ↔ ct P ≠ 0 := by
    simp [wt, mul_ne_zero_iff, Real.exp_ne_zero]
  have hwf (P) : wf P ≠ 0 ↔ cf P ≠ 0 := by
    simp [wf, mul_ne_zero_iff, Real.exp_ne_zero]
  have htsize (P) (hP : P ∈ S) (_ : wt P ≠ 0) : 1 ≤ P.card := by
    have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.1
    exact Finset.card_pos.mpr hne
  have hfsize (P) (hP : P ∈ S) (hn : wf P ≠ 0) : B ≤ P.card :=
    hfatSize P (Finset.mem_filter.mp hP).1 ((hwf P).mp hn)
  have htweight (P) (hP : P ∈ S) : wt P ≤ Real.exp (-A / 2) ^ P.card := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hct P (Finset.mem_filter.mp hP).1)
        (Real.exp_nonneg (A * P.card / 2))) (Real.exp_nonneg (-ζ * P.card))
    have hdamp : -ζ * (P.card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hζ.le) (Nat.cast_nonneg _)
    apply hh.trans
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    linarith
  have hfweight (P) (hP : P ∈ S) : wf P ≤ Real.exp (ε - ζ) ^ P.card := by
    have hh := mul_le_mul_of_nonneg_right (hcf P (Finset.mem_filter.mp hP).1)
      (Real.exp_nonneg (-ζ * P.card))
    apply hh.trans_eq
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  have htcard (s : ℕ) :
      (((S.filter (fun P => wt P ≠ 0)).filter (fun P => P.card = s)).card : ℝ) ≤ C₀ ^ s := by
    convert htcount s using 1
    congr 2
    ext P
    simp only [S, Finset.mem_filter, hwt]
    tauto
  have hfcard (s : ℕ) :
      (((S.filter (fun P => wf P ≠ 0)).filter (fun P => P.card = s)).card : ℝ) ≤ Real.exp ε ^ s := by
    rw [← Real.exp_nat_mul]
    convert hfcount s using 1
    · congr 2
      ext P
      simp only [S, Finset.mem_filter, hwf]
      tauto
    · rw [mul_comm]
  have hb := markedSize_activitySum_le_of_bounds S Finset.card wt wf A B C₀ ε ζ
    hC₀ hB hε hζ hζ1 hεζ hthinHalf hthinA htsize hfsize htweight hfweight htcard hfcard
  convert hb using 1
  change ((∑ P ∈ S, markedDampedActivity (markedEnhancedActivity ct cf A) ζ P : ℝ≥0) : ℝ) = _
  push_cast
  apply Finset.sum_congr rfl
  intro P _
  change (((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ)) *
    Real.exp (-ζ * P.card)) = wt P + wf P
  dsimp only [wt, wf]
  ring

/-- Passing from every rooted sum to its defined supremum costs no
volume factor (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedActivitySup_le_of_rootBounds (n Θ₁ Θ₂ : ℕ+)
    (w : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (ζ M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ v, (markedRootActivity n Θ₁ Θ₂ w ζ v : ℝ) ≤ M) :
    (markedActivitySup n Θ₁ Θ₂ w ζ : ℝ) ≤ M := by
  change markedActivitySup n Θ₁ Θ₂ w ζ ≤ (⟨M, hM⟩ : ℝ≥0)
  apply Finset.sup_le
  intro v _
  exact hv v

/-- The supremum form of the actual finite activity bound. All pattern
coefficients and counts in the premises refer to the existing honeycomb
carrier, not to presentation codes (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedActivitySup_le_of_coefficientBounds (n Θ₁ Θ₂ : ℕ+)
    (ct cf : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (A B C₀ ε ζ : ℝ) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hεζ : 4 * ε ≤ ζ)
    (hthinHalf : C₀ * Real.exp (-A / 2) ≤ 1 / 2)
    (hthinA : C₀ * Real.exp (-A / 2) ≤ Real.exp (-A / 3))
    (hct : ∀ P ∈ markedActivityPatterns n Θ₁ Θ₂,
      (ct P : ℝ) ≤ Real.exp (-A * P.card))
    (hcf : ∀ P ∈ markedActivityPatterns n Θ₁ Θ₂,
      (cf P : ℝ) ≤ Real.exp (ε * P.card))
    (hfatSize : ∀ P ∈ markedActivityPatterns n Θ₁ Θ₂, cf P ≠ 0 → B ≤ P.card)
    (htcount : ∀ v s,
      (((markedActivityPatterns n Θ₁ Θ₂).filter (fun P =>
        v ∈ TorusPatterns.lozengePatternSupport P ∧ ct P ≠ 0 ∧ P.card = s)).card : ℝ) ≤ C₀ ^ s)
    (hfcount : ∀ v s,
      (((markedActivityPatterns n Θ₁ Θ₂).filter (fun P =>
        v ∈ TorusPatterns.lozengePatternSupport P ∧ cf P ≠ 0 ∧ P.card = s)).card : ℝ) ≤
          Real.exp (ε * s)) :
    (markedActivitySup n Θ₁ Θ₂ (markedEnhancedActivity ct cf A) ζ : ℝ) ≤
      2 * Real.exp (-A / 3) + 4 * ζ⁻¹ * Real.exp (-ζ * B / 2) := by
  apply markedActivitySup_le_of_rootBounds n Θ₁ Θ₂ _ ζ _ (by positivity)
  intro v
  exact markedRootActivity_le_of_coefficientBounds n Θ₁ Θ₂ ct cf A B C₀ ε ζ
    hC₀ hB hε hζ hζ1 hεζ hthinHalf hthinA v hct hcf hfatSize (htcount v) (hfcount v)

/-- The two elementary restrictions on the thin geometric ratio hold
eventually for every fixed count base and every positive common thin
constant (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedThinRatios_eventually (C₀ c : ℝ) (hc : 0 < c) :
    ∀ᶠ β : ℝ in atTop,
      C₀ * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 2) ≤ 1 / 2 ∧
      C₀ * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 2) ≤
        Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 3) := by
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul_atTop hc
  have h₂ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hp.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul C₀
  have h₆ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hp.atTop_div_const (by norm_num : (0 : ℝ) < 6))).const_mul C₀
  simp only [mul_zero] at h₂ h₆
  filter_upwards [h₂.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    h₆.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with β h₂ h₆
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, neg_div, mul_zero] using h₂
  · have hh := mul_le_mul_of_nonneg_right h₆
      (Real.exp_nonneg (-(c * β ^ (2 / 5 : ℝ)) / 3))
    simp only [Function.comp_def, one_mul] at hh
    convert hh using 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring

end
end TiltedIsing.Impl.RG

/-!
## `markedActivitySup_le_of_coefficientBounds`

```lean
theorem markedActivitySup_le_of_coefficientBounds (n Θ₁ Θ₂ : ℕ+)
    (ct cf : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (A B C₀ ε ζ : ℝ) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hεζ : 4 * ε ≤ ζ)
    (hthinHalf : C₀ * Real.exp (-A / 2) ≤ 1 / 2)
    (hthinA : C₀ * Real.exp (-A / 2) ≤ Real.exp (-A / 3))
    (hct : ∀ P ∈ markedActivityPatterns n Θ₁ Θ₂,
      (ct P : ℝ) ≤ Real.exp (-A * P.card))
    (hcf : ∀ P ∈ markedActivityPatterns n Θ₁ Θ₂,
      (cf P : ℝ) ≤ Real.exp (ε * P.card))
    (hfatSize : ∀ P ∈ markedActivityPatterns n Θ₁ Θ₂, cf P ≠ 0 → B ≤ P.card)
    (htcount : ∀ v s,
      (((markedActivityPatterns n Θ₁ Θ₂).filter (fun P =>
        v ∈ TorusPatterns.lozengePatternSupport P ∧ ct P ≠ 0 ∧ P.card = s)).card : ℝ) ≤ C₀ ^ s)
    (hfcount : ∀ v s,
      (((markedActivityPatterns n Θ₁ Θ₂).filter (fun P =>
        v ∈ TorusPatterns.lozengePatternSupport P ∧ cf P ≠ 0 ∧ P.card = s)).card : ℝ) ≤
          Real.exp (ε * s)) :
    (markedActivitySup n Θ₁ Θ₂ (markedEnhancedActivity ct cf A) ζ : ℝ) ≤
      2 * Real.exp (-A / 3) + 4 * ζ⁻¹ * Real.exp (-ζ * B / 2)
```

* the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: the left side is the DEFINED supremum of actual rooted enhanced, damped activities on the quotient honeycomb.
* Uniformity in volume and root: the constants on the right have no dependence on n, Θ₁, Θ₂ or the root; the root is universally quantified in the count ingredients.
* Thin numerical ingredient: hct; fat numerical ingredient: hcf; minimum fat size: hfatSize.
* Rooted counts of NONZERO coefficients: htcount and hfcount; the two supports can overlap.
* Small-damping and large-thin-exponent restrictions: hζ, hζ1, hεζ, hthinHalf, hthinA; markedThinRatios_eventually proves the latter two eventually.
* The conclusion is the source two-tail bound with explicit absolute constants 2 and 4.
* This is a CONDITIONAL HELPER, not the source #activity-sum node. The physical mixed-coefficient numerical ingredients have not been discharged. No premise is being presented as a proof of that source node.
-/
