-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# `prop:source-flow-bound`: growth of the running source coefficients from the affine recursion

§5.5.1 [`sec:bulk-sources`]. The proposition has two parts. The first (Proposition 5.31 [`prop:source-flow-bound`], proved in the proof of Proposition 5.31 [`prop:source-flow-bound`]
from the source-tree estimate GMT20 Prop. 3 and §6.4.9, arXiv:1904.07526) is the exact causal
affine recursion `eq:source-flow-recursion`
`Γ_{j+1} = (1 + z_{j+1})⁻¹ Γ_j + Σ_{k ≤ j} M_{j,k} Γ_k + h_j`
with `‖M_{j,k}‖ ≤ C d_β 2^{-ϑ(j-k)}`, `|h_j| ≤ C d_β 2^{-ϑ j}`, `ϑ = 3/4`. The second
(Proposition 5.31 [`prop:source-flow-bound`], proved in §5.5.1 [`sec:bulk-sources`]) is the uniqueness of the solution for its prescribed
initial value and the growth bound `eq:source-growth-bound`, `|Γ_j| ≤ C 2^{η_β j}`,
`0 ≤ η_β ≤ C d_β`.

This file proves the SECOND part from the first, exactly by the source's argument: with
`B_j = max{1, max_{k ≤ j} |Γ_k|}`,
`|Γ_{j+1}| ≤ (1 + C d²) B_j + C d Σ_{k ≤ j} 2^{-ϑ(j-k)} B_j + C d ≤ (1 + C₁ d) B_j`,
whence `B_{j+1} ≤ (1 + C₁ d) B_j` and `|Γ_j| ≤ B_0 (1 + C₁ d)^j = B_0 2^{η j}` with
`η = log₂(1 + C₁ d) ≤ C₁ d / log 2`; uniqueness by causality. The bound
`|(1 + z)⁻¹| ≤ 1 + 2|z|` for `|z| ≤ 1/2` (the step "Since `|z_{j+1}| ≤ C d_β²`, we have
`|(1+z_{j+1})⁻¹| ≤ 1 + C d_β²`", the proof of Proposition 5.31 [`prop:source-flow-bound`]) is `norm_inv_one_add_le`.

The first part (the recursion and the bounds on `M_{j,k}`, `h_j`) is NOT proved here: it is the
source-tree estimate (core (A)); here it is the hypothesis of the step. The coefficient space is an
arbitrary normed space over `ℂ` (the source's `Γ_j` is a finite-dimensional vector), the matrices
are continuous linear maps, and `2^{-ϑ(j-k)}` is written `r^{j-k}` with `r = 2^{-ϑ}`
(`rpow_neg_mul_eq_pow`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- `2^{-ϑ m} = (2^{-ϑ})^m`: the source's memory factor in power form. -/
theorem rpow_neg_mul_eq_pow (ϑ : ℝ) (m : ℕ) :
    (2 : ℝ) ^ (-(ϑ * (m : ℝ))) = ((2 : ℝ) ^ (-ϑ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- `|(1 + z)⁻¹| ≤ 1 + 2|z|` for `|z| ≤ 1/2` (the proof of Proposition 5.31 [`prop:source-flow-bound`]: "Since `|z_{j+1}| ≤ C d_β²`, we
have `|(1+z_{j+1})⁻¹| ≤ 1 + C d_β²`", with the constant doubled). -/
theorem norm_inv_one_add_le (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : ‖(1 + z)⁻¹‖ ≤ 1 + 2 * ‖z‖ := by
  have h1 : 1 - ‖z‖ ≤ ‖1 + z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-z)
    simp only [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hpos : 0 < 1 - ‖z‖ := by linarith
  rw [norm_inv]
  rw [inv_le_comm₀ (lt_of_lt_of_le hpos h1) (by positivity)]
  refine le_trans ?_ h1
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [norm_nonneg z]

/-- `Σ_{k ≤ j} r^{j-k} ≤ 1/(1-r)` for `0 ≤ r < 1`. -/
theorem sum_range_pow_sub_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), r ^ (j - k) ≤ 1 / (1 - r) := by
  have hrefl := Finset.sum_range_reflect (fun k => r ^ k) (j + 1)
  simp only [add_tsub_cancel_right] at hrefl
  rw [hrefl]
  rw [geom_sum_eq hr1.ne (j + 1)]
  have h1r : 0 < 1 - r := by linarith
  have hp : 0 ≤ r ^ (j + 1) := pow_nonneg hr0 _
  rw [show (r ^ (j + 1) - 1) / (r - 1) = (1 - r ^ (j + 1)) / (1 - r) by
    rw [div_eq_div_iff (by linarith) h1r.ne']; ring]
  exact div_le_div_of_nonneg_right (by linarith) h1r.le

/-- **The growth bound of `prop:source-flow-bound`** (§5.5.1 [`sec:bulk-sources`]), from the affine recursion
`eq:source-flow-recursion` with the bounds of Proposition 5.31 [`prop:source-flow-bound`] (hypotheses `hrec`, `hc`, `hM`, `hh`).
With `r = 2^{-ϑ} < 1` and `0 ≤ d ≤ 1`, every `Γ_j` satisfies
`‖Γ_j‖ ≤ max(1, ‖Γ_0‖) (1 + C₁ d)^j`, `C₁ = 2C + C/(1 - r)`, a constant depending only on `C` and
`ϑ`. The normalization factor `c_j = (1 + z_{j+1})⁻¹` enters only through `‖c_j‖ ≤ 1 + C d²`. -/
theorem sourceFlowCoefficient_growth_of_affineRecursion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Γ : ℕ → E) (c : ℕ → ℂ) (M : ℕ → ℕ → E →L[ℂ] E) (h : ℕ → E)
    (hrec : ∀ j, Γ (j + 1) = c j • Γ j + ∑ k ∈ Finset.range (j + 1), M j k (Γ k) + h j)
    (C d r : ℝ) (hC : 0 ≤ C) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : ∀ j, ‖c j‖ ≤ 1 + C * d ^ 2)
    (hM : ∀ j k, k ≤ j → ‖M j k‖ ≤ C * d * r ^ (j - k))
    (hh : ∀ j, ‖h j‖ ≤ C * d) (j : ℕ) :
    ‖Γ j‖ ≤ max 1 ‖Γ 0‖ * (1 + (2 * C + C / (1 - r)) * d) ^ j := by
  set B₀ := max 1 ‖Γ 0‖ with hB₀
  set q := 1 + (2 * C + C / (1 - r)) * d with hq
  have h1r : 0 < 1 - r := by linarith
  have hCr : 0 ≤ C / (1 - r) := div_nonneg hC h1r.le
  have hq1 : 1 ≤ q := by
    have : 0 ≤ (2 * C + C / (1 - r)) * d := mul_nonneg (by linarith) hd0
    linarith
  have hB₀1 : 1 ≤ B₀ := le_max_left _ _
  -- the claim: every `‖Γ k‖, k ≤ j`, is at most `B₀ q^j`
  have key : ∀ j, ∀ k ≤ j, ‖Γ k‖ ≤ B₀ * q ^ j := by
    intro j
    induction j with
    | zero =>
      intro k hk
      rw [Nat.le_zero.1 hk, pow_zero, mul_one]
      exact le_max_right _ _
    | succ j ih =>
      have hqj : 1 ≤ B₀ * q ^ j := one_le_mul_of_one_le_of_one_le hB₀1 (one_le_pow₀ hq1)
      have hBq : B₀ * q ^ j ≤ B₀ * q ^ (j + 1) := by
        rw [pow_succ]
        nlinarith [hq1, hqj]
      intro k hk
      rcases Nat.lt_or_ge k (j + 1) with hk' | hk'
      · exact (ih k (Nat.lt_succ_iff.1 hk')).trans hBq
      · have hkj : k = j + 1 := le_antisymm hk hk'
        subst hkj
        set Bj := B₀ * q ^ j
        -- the three terms of the recursion
        have t1 : ‖c j • Γ j‖ ≤ (1 + C * d ^ 2) * Bj := by
          rw [norm_smul]
          exact mul_le_mul (hc j) (ih j le_rfl) (norm_nonneg _) (by positivity)
        have t2 : ‖∑ k ∈ Finset.range (j + 1), M j k (Γ k)‖ ≤ C * d * (1 / (1 - r)) * Bj := by
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ k ∈ Finset.range (j + 1), ‖M j k (Γ k)‖ ≤ C * d * Bj * r ^ (j - k) := by
            intro k hk
            have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
            refine ((M j k).le_opNorm _).trans ?_
            calc ‖M j k‖ * ‖Γ k‖ ≤ (C * d * r ^ (j - k)) * Bj :=
                  mul_le_mul (hM j k hkj) (ih k hkj) (norm_nonneg _)
                    (mul_nonneg (mul_nonneg hC hd0) (pow_nonneg hr0 _))
              _ = C * d * Bj * r ^ (j - k) := by ring
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.mul_sum]
          have hs := sum_range_pow_sub_le r hr0 hr1 j
          have hnn : 0 ≤ C * d * Bj := mul_nonneg (mul_nonneg hC hd0) (by linarith)
          calc C * d * Bj * ∑ i ∈ Finset.range (j + 1), r ^ (j - i)
              ≤ C * d * Bj * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hs hnn
            _ = C * d * (1 / (1 - r)) * Bj := by ring
        have t3 : ‖h j‖ ≤ C * d * Bj := by
          have := hh j
          have hCd : 0 ≤ C * d := mul_nonneg hC hd0
          nlinarith
        rw [hrec j]
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) t3).trans ?_
        have hd2 : C * d ^ 2 ≤ C * d := by
          have : d ^ 2 ≤ d := by nlinarith
          exact mul_le_mul_of_nonneg_left this hC
        have hBj0 : 0 ≤ Bj := by linarith
        have : (1 + C * d ^ 2) * Bj + C * d * (1 / (1 - r)) * Bj + C * d * Bj ≤ q * Bj := by
          rw [hq]
          have e : C * d * (1 / (1 - r)) = C / (1 - r) * d := by
            field_simp
          rw [e]
          nlinarith [mul_le_mul_of_nonneg_right hd2 hBj0]
        calc ‖c j • Γ j‖ + ‖∑ k ∈ Finset.range (j + 1), M j k (Γ k)‖ + C * d * Bj
            ≤ (1 + C * d ^ 2) * Bj + C * d * (1 / (1 - r)) * Bj + C * d * Bj := by
              linarith [t1, t2]
          _ ≤ q * Bj := this
          _ = B₀ * q ^ (j + 1) := by rw [pow_succ]; ring
  exact key j j le_rfl

/-- **The exponent form** `|Γ_j| ≤ B₀ 2^{η j}` with `0 ≤ η ≤ C₁ d / log 2` (§5.5.1 [`sec:bulk-sources`],
`η_β = log₂(1 + C₁ d_β)`). -/
theorem sourceFlowCoefficient_growth_rpow_of_affineRecursion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Γ : ℕ → E) (c : ℕ → ℂ) (M : ℕ → ℕ → E →L[ℂ] E) (h : ℕ → E)
    (hrec : ∀ j, Γ (j + 1) = c j • Γ j + ∑ k ∈ Finset.range (j + 1), M j k (Γ k) + h j)
    (C d r : ℝ) (hC : 0 ≤ C) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : ∀ j, ‖c j‖ ≤ 1 + C * d ^ 2)
    (hM : ∀ j k, k ≤ j → ‖M j k‖ ≤ C * d * r ^ (j - k))
    (hh : ∀ j, ‖h j‖ ≤ C * d) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ (2 * C + C / (1 - r)) / Real.log 2 * d ∧
      ∀ j : ℕ, ‖Γ j‖ ≤ max 1 ‖Γ 0‖ * (2 : ℝ) ^ (η * (j : ℝ)) := by
  set C₁ := 2 * C + C / (1 - r) with hC₁
  have h1r : 0 < 1 - r := by linarith
  have hC₁0 : 0 ≤ C₁ := by have := div_nonneg hC h1r.le; linarith
  have hx : 0 ≤ C₁ * d := mul_nonneg hC₁0 hd0
  have hqpos : 0 < 1 + C₁ * d := by linarith
  refine ⟨Real.logb 2 (1 + C₁ * d), ?_, ?_, ?_⟩
  · exact Real.logb_nonneg (by norm_num) (by linarith)
  · rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    have hl := Real.log_le_sub_one_of_pos hqpos
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc Real.log (1 + C₁ * d) ≤ C₁ * d := by linarith
      _ = C₁ / Real.log 2 * d * Real.log 2 := by field_simp
  · intro j
    have hg := sourceFlowCoefficient_growth_of_affineRecursion Γ c M h hrec C d r hC hd0 hd1 hr0
      hr1 hc hM hh j
    have e : (2 : ℝ) ^ (Real.logb 2 (1 + C₁ * d) * (j : ℝ)) = (1 + C₁ * d) ^ j := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hqpos,
        Real.rpow_natCast]
    rw [e]
    exact hg

/-- **Uniqueness by causality** (§5.5.1 [`sec:bulk-sources`]): two solutions of the affine recursion with the
same initial value coincide; `Γ_{j+1}` is determined by `Γ_0, …, Γ_j` and no division by a source
coefficient is involved. -/
theorem sourceFlowCoefficient_unique_of_affineRecursion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Γ Γ' : ℕ → E) (c : ℕ → ℂ) (M : ℕ → ℕ → E →L[ℂ] E) (h : ℕ → E)
    (hrec : ∀ j, Γ (j + 1) = c j • Γ j + ∑ k ∈ Finset.range (j + 1), M j k (Γ k) + h j)
    (hrec' : ∀ j, Γ' (j + 1) = c j • Γ' j + ∑ k ∈ Finset.range (j + 1), M j k (Γ' k) + h j)
    (h0 : Γ 0 = Γ' 0) : Γ = Γ' := by
  have key : ∀ j, ∀ k ≤ j, Γ k = Γ' k := by
    intro j
    induction j with
    | zero => intro k hk; rw [Nat.le_zero.1 hk]; exact h0
    | succ j ih =>
      intro k hk
      rcases Nat.lt_or_ge k (j + 1) with hk' | hk'
      · exact ih k (Nat.lt_succ_iff.1 hk')
      · have hkj : k = j + 1 := le_antisymm hk hk'
        subst hkj
        rw [hrec j, hrec' j, ih j le_rfl]
        congr 2
        exact Finset.sum_congr rfl fun k hk => by
          rw [ih k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  funext j
  exact key j j le_rfl

end TiltedIsing.Impl.RG

end

/-!
## Statements

* `sourceFlowCoefficient_growth_of_affineRecursion` — source: Proposition 5.31 [`prop:source-flow-bound`] (`eq:source-growth-bound`), proof §5.5.1 [`sec:bulk-sources`]. Lean: for `Γ : ℕ → E` satisfying
  `Γ (j+1) = c j • Γ j + Σ_{k ≤ j} M j k (Γ k) + h j` with `‖c j‖ ≤ 1 + C d²`,
  `‖M j k‖ ≤ C d r^{j-k}` (`k ≤ j`), `‖h j‖ ≤ C d`, `0 ≤ d ≤ 1`, `0 ≤ r < 1`:
  `‖Γ j‖ ≤ max(1, ‖Γ 0‖) (1 + (2C + C/(1-r)) d)^j` for every `j`. Quantifiers: all data and
  constants first, then `j`; the growth constant `C₁ = 2C + C/(1-r)` depends only on `C` and `r`.
  Premises: the recursion and its three bounds are the FIRST part of the proposition
  (Proposition 5.31 [`prop:source-flow-bound`]), not proved here (source-tree estimate; core (A)); `d ≤ 1` is "sufficiently
  large `β`"; `|h_j| ≤ C d` is weaker than the source's `C d 2^{-ϑ j}`; `r = 2^{-ϑ}`
  (`rpow_neg_mul_eq_pow`). `B_0 ≤ C` (`eq:initial-source-coefficient`) is not used: the bound is
  stated with `max(1, ‖Γ_0‖)`.
* `sourceFlowCoefficient_growth_rpow_of_affineRecursion` — the same with `2^{η j}`,
  `0 ≤ η ≤ C₁ d / log 2` (§5.5.1 [`sec:bulk-sources`], `η_β = log₂(1 + C₁ d_β) ≤ C d_β`).
* `sourceFlowCoefficient_unique_of_affineRecursion` — "The recursion has a unique solution for its
  prescribed initial value" (Proposition 5.31 [`prop:source-flow-bound`]; proof §5.5.1 [`sec:bulk-sources`], causality).
* `norm_inv_one_add_le` — `|(1+z)⁻¹| ≤ 1 + 2|z|` for `|z| ≤ 1/2` (the proof of Proposition 5.31 [`prop:source-flow-bound`]).
-/
