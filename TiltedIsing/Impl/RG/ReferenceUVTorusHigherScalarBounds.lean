-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarIncrementReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousCutoffMemory
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import Mathlib.Tactic

/-! # Higher source orders at the matching scale -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- The raw weighted scalar series in a fixed source frame. -/
@[expose] noncomputable def referenceUV_uvScalarSeries {q : ℕ}
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (γ : ℝ≥0∞)
    (W : ℕ → (Fin q → Bool) → (Fin 0 → Bool × Bool) →
      VectorMeasure ((Fin 0 ⊕ Fin q) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ∑' r, γ^r*∑ χ, ∑ α, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W r χ α).variation

private theorem scalar_series_add_le {q : ℕ}
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (γ : ℝ≥0∞)
    (W V : ℕ → (Fin q → Bool) → (Fin 0 → Bool × Bool) →
      VectorMeasure ((Fin 0 ⊕ Fin q) → ℝ × ℝ) ℂ) :
    referenceUV_uvScalarSeries L κ γ (fun r χ α => W r χ α+V r χ α) ≤
      referenceUV_uvScalarSeries L κ γ W + referenceUV_uvScalarSeries L κ γ V := by
  unfold referenceUV_uvScalarSeries
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro r
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul' le_rfl
  refine Finset.sum_le_sum fun χ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)

private theorem scalar_source_factor_le
    (ρ : ℝ) (hρ : 0 < ρ) (k : ℤ) (hk : 0 ≤ k) (q : ℕ) (hq : 3 ≤ q) :
    ENNReal.ofReal (ρ⁻¹^q*(2 : ℝ)^((2-(q:ℤ))*k)) ≤ ENNReal.ofReal (ρ⁻¹^q)*ENNReal.ofReal ((2 : ℝ)^(-k)) := by
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply zpow_le_zpow_right₀ (by norm_num)
  have he := mul_le_mul_of_nonneg_right (by omega : (2-(q:ℤ)) ≤ -1) hk
  simpa only [neg_mul, one_mul] using he

private theorem inverse_two_pow_succ (h : ℤ) :
    ENNReal.ofReal ((2 : ℝ)^(-(h+1))) = (1/2 : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-h)) := by
  rw [show -(h+1) = -1 + -h by omega, zpow_add₀ (by norm_num), ENNReal.ofReal_mul (by positivity)]
  have he : ENNReal.ofReal ((2 : ℝ)^(-1:ℤ)) = (1/2 : ℝ≥0∞) := by
    rw [zpow_neg_one, ← one_div, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [he]

/-- The higher scalar series is the sum of actual shell increments.
A geometric bound for each shell gives a cutoff-independent result. -/
theorem referenceUV_torusHigherScalarSeries_le_of_shellBudget
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (lo hi : ℤ) (hlo : 0 ≤ lo)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (κ ρ : ℝ) (hρ : 0 < ρ)
    (γ B : ℝ≥0∞) {q : ℕ} (hq : 3 ≤ q) (j : Fin q)
    (hstep : ∀ (k : ℤ) (m : ℕ), lo < k → k+(m:ℤ) = hi →
      referenceUV_uvScalarMass L κ γ (referenceUV_sourceFugacity ρ k) k (fun r χ α =>
        referenceUV_torusCoefficient (r := r) L hL v χ α M (k-1) (1+m) (.inr j) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M k m (.inr j)) ≤ B) :
    ∀ (n : ℕ) (h : ℤ), lo ≤ h → h+(n:ℤ) = hi →
      referenceUV_uvScalarSeries L κ γ (fun r χ α =>
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j)) ≤
        (ENNReal.ofReal (ρ⁻¹^q)*B)*ENNReal.ofReal ((2 : ℝ)^(-h)) := by
  let W (h : ℤ) (n r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) :=
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j)
  let mass := referenceUV_uvScalarSeries (q := q) L κ γ
  let a := ENNReal.ofReal (ρ⁻¹^q)
  change ∀ (n : ℕ) (h : ℤ), lo ≤ h → h+(n:ℤ) = hi → mass (W h n) ≤ _
  intro n
  induction n with
  | zero =>
    intro h _ _
    have hz (r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) : W h 0 r χ α = 0 :=
      referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices (by omega) L hL v hv χ α M h (.inr j)
    simp [mass, referenceUV_uvScalarSeries, hz]
  | succ n ih =>
    intro h hh hn
    let k := h+1
    have hk : k+(n:ℤ) = hi := by dsimp [k]; omega
    let D (r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) :=
      W h (n+1) r χ α-W k n r χ α
    have hD : mass D ≤ (a*B)*ENNReal.ofReal ((2 : ℝ)^(-k)) := by
      have H := referenceUV_uvScalarSeries_le_of_normalizedMass L κ γ k ρ hρ B _
        (hstep k n (by dsimp [k]; omega) hk)
      rw [show k-1 = h by dsimp [k]; omega, Nat.add_comm 1 n] at H
      exact H.trans ((mul_le_mul' (scalar_source_factor_le ρ hρ k (by dsimp [k]; omega) q hq)
        (le_rfl (a := B))).trans_eq (mul_right_comm _ _ _))
    have hsplit : W h (n+1) = fun r χ α => D r χ α + W k n r χ α := by
      funext r χ α
      exact (sub_add_cancel _ _).symm
    rw [hsplit]
    refine (scalar_series_add_le L κ γ D _).trans ?_
    refine (add_le_add hD (ih k (by dsimp [k]; omega) hk)).trans_eq ?_
    have he : (2 : ℝ≥0∞)*(1/2 : ℝ≥0∞) = 1 := by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    change (a*B)*ENNReal.ofReal ((2 : ℝ)^(-(h+1))) +
      (a*B)*ENNReal.ofReal ((2 : ℝ)^(-(h+1))) = _
    rw [← two_mul, inverse_two_pow_succ]
    calc
      _ = (2*(1/2 : ℝ≥0∞))*((a*B)*ENNReal.ofReal ((2 : ℝ)^(-h))) := by ac_rfl
      _ = _ := by rw [he, one_mul]

/-- The higher scalar cutoff difference inherits the full fermion
cutoff rate. The one-half scale gain is stronger than the
three-quarters comparison rate. -/
theorem referenceUV_torusHigherScalarDifferenceSeries_le_of_shellBudget
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (lo hi : ℤ) (hlo : 0 ≤ lo)
    (p : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (κ ρ : ℝ) (hρ : 0 < ρ)
    (γ B D : ℝ≥0∞) (hD : D ≤ (1/2 : ℝ≥0∞)*B) {q : ℕ} (hq : 3 ≤ q) (j : Fin q)
    (hbase : referenceUV_uvScalarSeries L κ γ (fun r χ α =>
      referenceUV_torusCoefficient (r := r) L hL v χ α M hi p (.inr j)) ≤
        (ENNReal.ofReal (ρ⁻¹^q)*B)*ENNReal.ofReal ((2 : ℝ)^(-hi)))
    (hstep : ∀ (k : ℤ) (m : ℕ), lo < k → k+(m:ℤ) = hi →
      referenceUV_uvScalarMass L κ γ (referenceUV_sourceFugacity ρ k) k (fun r χ α =>
        (referenceUV_torusCoefficient (r := r) L hL v χ α M (k-1) (1+(m+p)) (.inr j) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M k (m+p) (.inr j)) -
        (referenceUV_torusCoefficient (r := r) L hL v χ α M (k-1) (1+m) (.inr j) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M k m (.inr j))) ≤ D*(3/4 : ℝ≥0∞)^m) :
    ∀ (n : ℕ) (h : ℤ), lo ≤ h → h+(n:ℤ) = hi →
      referenceUV_uvScalarSeries L κ γ (fun r χ α =>
        referenceUV_torusCoefficient (r := r) L hL v χ α M h (n+p) (.inr j) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j)) ≤
        (ENNReal.ofReal (ρ⁻¹^q)*B)*ENNReal.ofReal ((2 : ℝ)^(-h))*(3/4 : ℝ≥0∞)^n := by
  let W (h : ℤ) (n r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) :=
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr j)
  let mass := referenceUV_uvScalarSeries (q := q) L κ γ
  let F (h : ℤ) (n : ℕ) := fun r χ α => W h (n+p) r χ α-W h n r χ α
  let a := ENNReal.ofReal (ρ⁻¹^q)
  let θ : ℝ≥0∞ := 3/4
  change ∀ (n : ℕ) (h : ℤ), lo ≤ h → h+(n:ℤ) = hi → mass (F h n) ≤ (a*B)*_ * θ^n
  intro n
  induction n with
  | zero =>
    intro h _ he
    have hh : h = hi := by simpa using he
    subst h
    have hz (r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) : W hi 0 r χ α = 0 :=
      referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices (by omega) L hL v hv χ α M hi (.inr j)
    simpa only [F, Nat.zero_add, hz, sub_zero, pow_zero, mul_one] using hbase
  | succ n ih =>
    intro h hh hn
    let k := h+1
    have hk : k+(n:ℤ) = hi := by dsimp [k]; omega
    let Z (r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) :=
      (W h (n+1+p) r χ α-W k (n+p) r χ α)-(W h (n+1) r χ α-W k n r χ α)
    let s (h : ℤ) := ENNReal.ofReal ((2 : ℝ)^(-h))
    have hZ : mass Z ≤ (a*D)*s k*θ^n := by
      have H := referenceUV_uvScalarSeries_le_of_normalizedMass L κ γ k ρ hρ (D*θ^n) _
        (hstep k n (by dsimp [k]; omega) hk)
      rw [show k-1 = h by dsimp [k]; omega, show 1+(n+p) = n+1+p by omega, Nat.add_comm 1 n] at H
      exact H.trans ((mul_le_mul' (scalar_source_factor_le ρ hρ k (by dsimp [k]; omega) q hq)
        (le_rfl (a := D*θ^n))).trans_eq (by change (a*s k)*(D*θ^n) = _; ac_rfl))
    have he : F h (n+1) = fun r χ α => Z r χ α+F k n r χ α := by
      funext r χ α
      unfold F Z
      abel
    rw [he]
    refine (scalar_series_add_le L κ γ Z _).trans ?_
    have hF := ih k (by dsimp [k]; omega) hk
    change mass (F k n) ≤ (a*B)*s k*θ^n at hF
    calc
      _ ≤ (a*D)*s k*θ^n+(a*B)*s k*θ^n := add_le_add hZ hF
      _ ≤ (a*((1/2 : ℝ≥0∞)*B))*s k*θ^n+(a*B)*s k*θ^n :=
        add_le_add (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hD) le_rfl) le_rfl) le_rfl
      _ = _ := by
        have hs : s k = (1/2 : ℝ≥0∞)*s h := inverse_two_pow_succ h
        have hθ : (1/2 : ℝ≥0∞)+(1/2 : ℝ≥0∞)*(1/2 : ℝ≥0∞) = θ := by
          have H := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
            (show (1/2 : ℝ≥0)+(1/2 : ℝ≥0)*(1/2 : ℝ≥0) = 3/4 by norm_num)
          rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0),
            ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)] at H
          simpa only [ENNReal.coe_one, ENNReal.coe_ofNat, θ] using H
        change _ = (a*B)*s h*θ^(n+1)
        rw [hs, pow_succ' θ, ← hθ]
        ring

end TiltedIsing.Impl.RG
