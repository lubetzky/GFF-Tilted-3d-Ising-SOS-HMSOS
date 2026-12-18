-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusNonlinearShellNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellDifferenceTotalNorm
import Mathlib.Tactic

/-! # The full nonlinear torus shell cutoff difference -/

public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace TiltedIsing.Impl.RG

private theorem branchingDifferenceArity_factor_le (k : ℕ) (eta B N D : ℝ≥0∞)
    (hsmall : eta*B ≤ 1) (hN : N ≤ 2*B) :
    (((k+2).factorial : ℝ≥0∞))⁻¹ *
      (((k.factorial : ℝ≥0∞)/(4 : ℝ≥0∞)^(k+2) * eta^(k+1)) * (((k+2 : ℕ) : ℝ≥0∞) * (D*N^(k+1)))) ≤
      eta*B*D * (1/2 : ℝ≥0∞)^(k+2) := by
  have hNat : k.factorial*(k+2) ≤ (k+2).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, mul_comm k.factorial]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hcast : (k.factorial : ℝ≥0∞) * ((k+2 : ℕ) : ℝ≥0∞) ≤
      ((k+2).factorial : ℝ≥0∞) := by exact_mod_cast hNat
  have hf : ((k+2).factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have hc : ((k+2).factorial : ℝ≥0∞)⁻¹ * ((k.factorial : ℝ≥0∞) * ((k+2 : ℕ) : ℝ≥0∞)) ≤ 1 :=
    (mul_le_mul' le_rfl hcast).trans_eq
      (ENNReal.inv_mul_cancel hf (ENNReal.natCast_ne_top _))
  have hp : (eta*B)^(k+1) ≤ eta*B := by
    simpa only [pow_one] using pow_le_pow_right_of_le_one' hsmall (show 1 ≤ k+1 by omega)
  have hgamma : eta^(k+1) * N^(k+1) ≤ (2 : ℝ≥0∞)^(k+1) * (eta*B) := by
    calc
      _ ≤ eta^(k+1) * (2*B)^(k+1) := mul_le_mul' le_rfl (pow_le_pow_left' hN _)
      _ = (2 : ℝ≥0∞)^(k+1) * (eta*B)^(k+1) := by
        rw [mul_pow, mul_pow]
        exact mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul' le_rfl hp
  have hhalves : ((4 : ℝ≥0∞)^(k+2))⁻¹ * (2 : ℝ≥0∞)^(k+1) ≤ (1/2 : ℝ≥0∞)^(k+2) := by
    have hconst : (4 : ℝ≥0∞)⁻¹ * 2 = 1/2 := by
      have h := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞))
        (show (4 : ℝ≥0)⁻¹ * 2 = 1/2 by norm_num)
      simpa only [ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_mul, ENNReal.coe_div', ENNReal.coe_one,
        ENNReal.coe_ofNat] using h
    calc
      _ ≤ ((4 : ℝ≥0∞)^(k+2))⁻¹ * (2 : ℝ≥0∞)^(k+2) :=
        mul_le_mul' le_rfl (pow_le_pow_right' (by norm_num) (by omega))
      _ = _ := by rw [ENNReal.inv_pow, ← mul_pow, hconst]
  calc
    _ = (((k+2).factorial : ℝ≥0∞)⁻¹ * ((k.factorial : ℝ≥0∞) * ((k+2 : ℕ) : ℝ≥0∞))) *
        (((4 : ℝ≥0∞)^(k+2))⁻¹ * (eta^(k+1)*N^(k+1))) * D := by
      rw [div_eq_mul_inv]
      ac_rfl
    _ ≤ 1 * (((4 : ℝ≥0∞)^(k+2))⁻¹ * ((2 : ℝ≥0∞)^(k+1) * (eta*B))) * D :=
      mul_le_mul' (mul_le_mul' hc (mul_le_mul' le_rfl hgamma)) le_rfl
    _ = (((4 : ℝ≥0∞)^(k+2))⁻¹ * (2 : ℝ≥0∞)^(k+1)) * (eta*B*D) := by simp only [one_mul]; ac_rfl
    _ ≤ (1/2 : ℝ≥0∞)^(k+2) * (eta*B*D) := mul_le_mul' hhalves le_rfl
    _ = _ := mul_comm _ _

/-- The weighted nonlinear cutoff difference in the actual torus
shell obeys the Lipschitz bound Lemma 1. -/
theorem referenceUV_torusNonlinearShell_difference_summedNorm_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n n' : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q)
    (B : ℝ≥0∞) :
    let Γ := 1000 * (2 : ℝ)^h
    let eta := ENNReal.ofReal (μ/Γ)
    let N (p : ℕ) := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputMass L hL v M h p δ A r q f
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f
    eta*B ≤ 1 → N n ≤ B → N n' ≤ B →
    (∑' r, ∑' q, γ^r * ζ^q *
      ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
        (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u.val α (j r q u) -
              referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n' v χ u.val α (j r q u)).variation))
      ≤ eta*B*D := by
  classical
  intro Γ eta N D hsmall hn hn'
  let S := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * (referenceUV_torusSteinerInputMass L hL v M h n δ A r q f +
    referenceUV_torusSteinerInputMass L hL v M h n' δ A r q f)
  have hS : S ≤ 2*B := by
    have he : S = N n + N n' := by unfold S N; simp_rw [mul_add, ENNReal.tsum_add]
    rw [he, two_mul]
    exact add_le_add hn hn'
  let W (k r q : ℕ) := if 0 < r+q then
    ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
      (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
        ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
          (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n (k+2) v χ u.val α (j r q u) -
              referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n' (k+2) v χ u.val α (j r q u)).variation)
    else 0
  have hΓ : 0 < Γ := by unfold Γ; positivity
  have harity (k : ℕ) : (∑' r, ∑' q, γ^r * ζ^q * W k r q) ≤
      (eta*B*D) * (1/2 : ℝ≥0∞)^(k+2) := by
    have ht := referenceUV_torusShellArityDifference_summedNorm_le (k+2) (by omega) L hL hL₁ M h hh hM n n'
      v hv δ μ a A hδ hμ ha hreserve hμbound γ ζ d U hU j
    dsimp only at ht
    have hf : ((k+2).factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
    calc
      _ = ((k+2).factorial : ℝ≥0∞)⁻¹ *
          (((k+2).factorial : ℝ≥0∞) * (∑' r, ∑' q, γ^r * ζ^q * W k r q)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hf (ENNReal.natCast_ne_top _), one_mul]
      _ ≤ ((k+2).factorial : ℝ≥0∞)⁻¹ *
          (ENNReal.ofReal ((k.factorial : ℝ) / (4 : ℝ)^(k+2) * (μ/Γ)^(k+1)) * (((k+2 : ℕ) : ℝ≥0∞) * (D*S^(k+1)))) :=
        mul_le_mul' le_rfl (by simpa [W, Γ, S, D] using ht)
      _ = ((k+2).factorial : ℝ≥0∞)⁻¹ *
          (((k.factorial : ℝ≥0∞) / (4 : ℝ≥0∞)^(k+2) * eta^(k+1)) * (((k+2 : ℕ) : ℝ≥0∞) * (D*S^(k+1)))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (div_nonneg hμ hΓ.le),
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
        norm_cast
      _ ≤ _ := branchingDifferenceArity_factor_le k eta B S D hsmall hS
  have hpoint (r q : ℕ) :
      (∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
        (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u.val α (j r q u) -
              referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n' v χ u.val α (j r q u)).variation)) ≤
        ∑' k, W k r q := by
    by_cases hp : 0 < r+q
    · refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range (r+q-1)))
      unfold referenceUV_torusNonlinearShellCoefficient W
      simp only [ite_eq_left hp, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
            ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
              ∑ k ∈ Finset.range (r+q-1),
                ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
                  (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n (k+2) v χ u.val α (j r q u) -
              referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n' (k+2) v χ u.val α (j r q u)).variation := by
          refine Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl
            (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => ?_)
          exact referenceUV_weightedVariation_finsetSum_le _ _ _
        _ = _ := by
          let F (u : U r q) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) (k : ℕ) :=
            ENNReal.ofReal (a^u.val.card) *
              ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
                (referenceUV_torusShellArityCoefficient (r := r) L hL M
                  (h-1) 1 n (k+2) v χ u.val α (j r q u) -
                    referenceUV_torusShellArityCoefficient (r := r) L hL M
                  (h-1) 1 n' (k+2) v χ u.val α (j r q u)).variation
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
    _ ≤ ∑' k : ℕ, (eta*B*D) * (1/2 : ℝ≥0∞)^(k+2) := ENNReal.tsum_le_tsum harity
    _ ≤ _ := by
      simp_rw [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      norm_num
      have half : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 2 = (2 : ℝ≥0∞)⁻¹ := by
        rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      exact mul_le_of_le_one_right' (by rw [half]; exact ENNReal.inv_le_one.mpr (by norm_num))

end TiltedIsing.Impl.RG
