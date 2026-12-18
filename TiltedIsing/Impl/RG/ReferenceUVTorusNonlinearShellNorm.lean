-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellTotalNorm
import Mathlib.Tactic

/-! # The nonlinear part of the one-step torus variation estimate -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- The actual contribution with at least two incoming blocks. At a
given bare order, higher arities have no occupied label family. -/
@[expose] noncomputable def referenceUV_torusNonlinearShellCoefficient
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) :
    VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ∑ k ∈ Finset.range (r+q-1), referenceUV_torusShellArityCoefficient (r := r)
    L hL M (h-1) 1 n (k+2) v χ u α j

private theorem branchingArity_factor_le (k : ℕ) (eta N : ℝ≥0∞)
    (hsmall : eta*N ≤ 1) :
    (((k+2).factorial : ℝ≥0∞))⁻¹ *
      (((k.factorial : ℝ≥0∞) / (2 : ℝ≥0∞)^(k+2)) * eta^(k+1) * N^(k+2)) ≤
      (eta * N^2 / 2) * (1/2 : ℝ≥0∞)^(k+2) := by
  have hn : (k.factorial : ℝ≥0∞) ≤ ((k+2).factorial : ℝ≥0∞)/2 := by
    have h : 2*k.factorial ≤ (k+2).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    apply (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).2
    rw [mul_comm]
    exact_mod_cast h
  have hc : ((k+2).factorial : ℝ≥0∞)⁻¹ * (k.factorial : ℝ≥0∞) ≤ 1/2 := by
    refine (mul_le_mul' le_rfl hn).trans_eq ?_
    have h0 : ((k+2).factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
    rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), one_mul, one_div]
  have hm : eta^(k+1)*N^(k+2) ≤ eta*N^2 := by
    have hpow : (eta*N)^k ≤ 1 := pow_le_one₀ zero_le hsmall
    calc
      _ = (eta*N)^k * (eta*N^2) := by rw [mul_pow, pow_add, pow_add, pow_one]; ac_rfl
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul' hpow (le_rfl (a := eta*N^2))
  calc
    _ = (((k+2).factorial : ℝ≥0∞)⁻¹ * (k.factorial : ℝ≥0∞)) *
        (eta^(k+1)*N^(k+2)) * (1/2 : ℝ≥0∞)^(k+2) := by
      rw [div_eq_mul_inv, one_div, ENNReal.inv_pow]
      ac_rfl
    _ ≤ (1/2 : ℝ≥0∞)*(eta*N^2)*(1/2 : ℝ≥0∞)^(k+2) :=
      mul_le_mul' (mul_le_mul' hc hm) le_rfl
    _ = _ := by simp only [div_eq_mul_inv, one_mul]; ac_rfl

/-- The weighted nonlinear remainder of the actual torus shell obeys
the quadratic bound Lemma 1. The finite selection of output
degrees may include scalar degrees with at least one source slot. -/
theorem referenceUV_torusNonlinearShell_summedNorm_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q) :
    let Γ := 1000 * (2 : ℝ)^h
    let eta := ENNReal.ofReal (μ/Γ)
    let N := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputMass L hL v M h n δ A r q f
    eta*N ≤ 1 →
    (∑' r, ∑' q, γ^r * ζ^q *
      ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
        (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u.val α (j r q u)).variation))
      ≤ eta * N^2 / 2 := by
  classical
  intro Γ eta N hsmall
  let W (k r q : ℕ) := if 0 < r+q then
    ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
      (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
        ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
          (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n (k+2) v χ u.val α (j r q u)).variation)
    else 0
  have hΓ : 0 < Γ := by unfold Γ; positivity
  have harity (k : ℕ) : (∑' r, ∑' q, γ^r * ζ^q * W k r q) ≤
      (eta * N^2 / 2) * (1/2 : ℝ≥0∞)^(k+2) := by
    have ht := referenceUV_torusShellArity_summedNorm_le (k+2) (by omega) L hL hL₁ M h hh hM n
      v hv δ μ a A hδ hμ ha hreserve hμbound γ ζ d U hU j
    dsimp only at ht
    have hf : ((k+2).factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
    calc
      _ = ((k+2).factorial : ℝ≥0∞)⁻¹ *
          (((k+2).factorial : ℝ≥0∞) * (∑' r, ∑' q, γ^r * ζ^q * W k r q)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hf (ENNReal.natCast_ne_top _), one_mul]
      _ ≤ ((k+2).factorial : ℝ≥0∞)⁻¹ *
          (ENNReal.ofReal ((k.factorial : ℝ) / (2 : ℝ)^(k+2) * (μ/Γ)^(k+1)) * N^(k+2)) :=
        mul_le_mul' le_rfl (by simpa [W, Γ, N] using ht)
      _ = ((k+2).factorial : ℝ≥0∞)⁻¹ *
          (((k.factorial : ℝ≥0∞) / (2 : ℝ≥0∞)^(k+2)) * eta^(k+1) * N^(k+2)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (div_nonneg hμ hΓ.le),
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
        norm_cast
      _ ≤ _ := branchingArity_factor_le k eta N hsmall
  have hpoint (r q : ℕ) :
      (∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
        (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u.val α (j r q u)).variation)) ≤
        ∑' k, W k r q := by
    by_cases hp : 0 < r+q
    · refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range (r+q-1)))
      unfold referenceUV_torusNonlinearShellCoefficient W
      simp only [if_pos hp]
      calc
        _ ≤ ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
            ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
              ∑ k ∈ Finset.range (r+q-1),
                ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
                  (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n (k+2) v χ u.val α (j r q u)).variation := by
          refine Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl
            (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => ?_)
          exact referenceUV_weightedVariation_finsetSum_le _ _ _
        _ = _ := by
          let F (u : U r q) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) (k : ℕ) :=
            ENNReal.ofReal (a^u.val.card) *
              ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
                (referenceUV_torusShellArityCoefficient (r := r) L hL M
                  (h-1) 1 n (k+2) v χ u.val α (j r q u)).variation
          simp_rw [Finset.mul_sum]
          change (∑ u, ∑ χ, ∑ α, ∑ k ∈ Finset.range (r+q-1), F u χ α k) =
            ∑ k ∈ Finset.range (r+q-1), ∑ u, ∑ χ, ∑ α, F u χ α k
          have hs (u : U r q) (χ : Fin q → Bool) :
              (∑ α, ∑ k ∈ Finset.range (r+q-1), F u χ α k) =
                ∑ k ∈ Finset.range (r+q-1), ∑ α, F u χ α k := Finset.sum_comm
          simp_rw [hs]
          have hs' (u : U r q) :
              (∑ χ, ∑ k ∈ Finset.range (r+q-1), ∑ α, F u χ α k) =
                ∑ k ∈ Finset.range (r+q-1), ∑ χ, ∑ α, F u χ α k := Finset.sum_comm
          simp_rw [hs']
          exact Finset.sum_comm
    · have hr : r+q-1 = 0 := by omega
      simp [referenceUV_torusNonlinearShellCoefficient, hr]
  calc
    _ ≤ ∑' r, ∑' q, γ^r * ζ^q * ∑' k, W k r q :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hpoint r q)
    _ = ∑' k, ∑' r, ∑' q, γ^r * ζ^q * W k r q := by
      simp_rw [← ENNReal.tsum_mul_left]
      calc
        _ = ∑' r, ∑' k, ∑' q, γ^r * ζ^q * W k r q :=
          tsum_congr fun r => ENNReal.tsum_comm
        _ = _ := ENNReal.tsum_comm
    _ ≤ ∑' k : ℕ, (eta * N^2 / 2) * (1/2 : ℝ≥0∞)^(k+2) := ENNReal.tsum_le_tsum harity
    _ ≤ _ := by
      simp_rw [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      norm_num
      have half : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 2 = (2 : ℝ≥0∞)⁻¹ := by
        rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      exact mul_le_of_le_one_right' (by rw [half]; exact ENNReal.inv_le_one.mpr (by norm_num))

end TiltedIsing.Impl.RG
