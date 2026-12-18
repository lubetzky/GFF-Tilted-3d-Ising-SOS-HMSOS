-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWPiVDecomp
public import TiltedIsing.Impl.KSW.KSWColumnIdentities

/-! # KSW Lemma 6.5, part 2: the column product

`∑_{s∈S} log|P̃(e^{2πir}, e^{2πis})| = n intprect(r) + log|1 − ξ w₊⁻ⁿ| + log|1 − ξ⁻¹ w₋ⁿ|`,
`ξ = e^{2πiψ}`, from `ksw_column_67` (KSW (67); the strip `S` is the set of `n`-th roots of `ξ`
rescaled to `e^{2πis}`). -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set MeasureTheory Metric
open scoped Classical Matrix

noncomputable section

theorem ksw_column_sum {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) {n : ℕ}
    (hn : 0 < n) {ψ : ℝ} {S : Finset ℝ}
    (hS : ∀ s, s ∈ S ↔ (∃ j : ℤ, s = 1 / (n : ℝ) * ((j : ℝ) + ψ)) ∧ -(1 / 2) ≤ s ∧ s < 1 / 2)
    {r : ℝ} (hr : |r| ≤ kswR1 c B)
    (hne : ∀ s ∈ S, kswModelSymbol A (kswCirc (2 * Real.pi * r)) (kswCirc (2 * Real.pi * s)) ≠ 0) :
    ∑ s ∈ S, kswPrect A r s = n * kswIntPrect A r +
      Real.log ‖1 - kswCirc (2 * Real.pi * ψ) * (kswRootPlus A (2 * Real.pi * r) ^ n)⁻¹‖ +
      Real.log ‖1 - (kswCirc (2 * Real.pi * ψ))⁻¹ * kswRootMinus A (2 * Real.pi * r) ^ n‖ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨j0, hj⟩ := ksw_strip_struct hn hS
  obtain ⟨hs, hdet, hg⟩ := ksw_column_hyps hc hA (2 * Real.pi * r)
  have hβ := ksw_beta_ne hc hA hr
  set θ := 2 * Real.pi * r with hθ
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
  have hζp : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  set α : ℂ := kswCirc (2 * Real.pi * (1 / (n : ℝ) * (((j0 : ℤ) : ℝ) + ψ))) with hα
  have hαn : α ^ n = kswCirc (2 * Real.pi * ψ) := by
    simp only [hα, kswCirc]
    rw [← Complex.exp_nat_mul]
    have : (n : ℂ) * (((2 * Real.pi * (1 / (n : ℝ) * ((j0 : ℝ) + ψ)) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * ψ : ℝ) : ℂ) * Complex.I + (j0 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hξ : kswCirc (2 * Real.pi * ψ) ≠ 0 := Complex.exp_ne_zero _
  have h67 := ksw_column_67 hs hdet hg hβ hn hζp hαn hξ
  have hterm : ∀ k : ℕ, ζ ^ k * α = kswCirc (2 * Real.pi * (1 / (n : ℝ) * (((j0 + k : ℤ) : ℝ) + ψ))) := by
    intro k
    simp only [hα, hζ, kswCirc]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast; field_simp; ring
  have hnz : ∀ k ∈ Finset.range n, kswModelSymbol A (kswCirc θ)
      (kswCirc (2 * Real.pi * (1 / (n : ℝ) * (((j0 + k : ℤ) : ℝ) + ψ)))) ≠ 0 := by
    have h1 := hj (fun s => if kswModelSymbol A (kswCirc θ) (kswCirc (2 * Real.pi * s)) = 0 then (1 : ℝ) else 0)
    have h2 : ∑ s ∈ S, (if kswModelSymbol A (kswCirc θ) (kswCirc (2 * Real.pi * s)) = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun s hs' => by simp [hne s hs'])
    rw [h2] at h1
    intro k hk hz
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h1.symm k hk
    simp only [hz, ite_true] at this
    exact one_ne_zero this
  have hprod_ne : ∏ i ∈ Finset.range n, kswModelSymbol A (kswCirc θ) (ζ ^ i * α) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [hterm]
    exact hnz k hk
  have hsum : ∑ k ∈ Finset.range n, kswPrect A r (1 / (n : ℝ) * (((j0 + k : ℤ) : ℝ) + ψ)) =
      Real.log ‖∏ i ∈ Finset.range n, kswModelSymbol A (kswCirc θ) (ζ ^ i * α)‖ := by
    rw [norm_prod, Real.log_prod (fun k hk => norm_ne_zero_iff.2 (by rw [hterm]; exact hnz k hk))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hterm]; rfl
  rw [hj, hsum, h67]
  have hne3 := hprod_ne
  rw [h67] at hne3
  have hGδ : 0 < kswG A θ + kswDelta A θ := by linarith [ksw_delta_nonneg (A := A) θ]
  have hZ := right_ne_zero_of_mul hne3
  have hXY := left_ne_zero_of_mul hne3
  have hY := right_ne_zero_of_mul hXY
  have hX : (((kswG A θ + kswDelta A θ : ℝ) : ℂ) ^ n) ≠ 0 := left_ne_zero_of_mul hXY
  rw [norm_mul, norm_mul, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 hX) (norm_ne_zero_iff.2 hY)) (norm_ne_zero_iff.2 hZ),
    Real.log_mul (norm_ne_zero_iff.2 hX) (norm_ne_zero_iff.2 hY), norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hGδ, Real.log_pow]
  rfl

/-- `u(θ) = −β(e^{iθ}) / (G+δ)(θ)`: `w₊⁻¹ = u`, `w₋ = ū`. -/
def kswU (A : Hessian) (θ : ℝ) : ℂ :=
  -kswBeta A (kswCirc θ) / ((kswG A θ + kswDelta A θ : ℝ) : ℂ)

variable {A : Hessian} {θ : ℝ} in
theorem ksw_rootPlus_inv (hβ : kswBeta A (kswCirc θ) ≠ 0) (hg : 0 < kswG A θ) :
    (kswRootPlus A θ)⁻¹ = kswU A θ := by
  have hδ := ksw_delta_nonneg (A := A) θ
  have hGδ : ((kswG A θ + kswDelta A θ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : kswG A θ + kswDelta A θ ≠ 0)
  rw [ksw_root_plus_eq, kswU]
  push_cast at hGδ ⊢
  have hGδ' : (kswG A θ : ℂ) + kswDelta A θ ≠ 0 := hGδ
  have h2 : -(kswG A θ : ℂ) - kswDelta A θ ≠ 0 := by
    intro h; apply hGδ'; linear_combination -h
  field_simp
  ring

variable {A : Hessian} {θ : ℝ} in
theorem ksw_rootMinus_eq_conj (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (hβ : kswBeta A (kswCirc θ) ≠ 0)
    (hg : 0 < kswG A θ) : kswRootMinus A θ = (starRingEnd ℂ) (kswU A θ) := by
  have hδ := ksw_delta_nonneg (A := A) θ
  have hGδ' : (kswG A θ : ℂ) + kswDelta A θ ≠ 0 := by
    exact_mod_cast (by linarith : kswG A θ + kswDelta A θ ≠ 0)
  have hn := ksw_norm_beta_sq_eq hs hdet θ
  have hnC : ((‖kswBeta A (kswCirc θ)‖ ^ 2 : ℝ) : ℂ) =
      kswBeta A (kswCirc θ) * (starRingEnd ℂ) (kswBeta A (kswCirc θ)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hn' := congrArg (fun x : ℝ => (x : ℂ)) hn
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add] at hn'
  rw [ksw_root_minus_eq, kswU]
  simp only [map_div₀, map_neg, Complex.conj_ofReal]
  push_cast
  have hβ' : (starRingEnd ℂ) (kswBeta A (kswCirc θ)) ≠ 0 := by simpa using hβ
  field_simp
  rw [hnC] at hn'
  linear_combination hn'

/-- The column sum in the symmetric form `n intprect + 2 log|1 − ξ uⁿ|`. -/
theorem ksw_column_sum' {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) {n : ℕ}
    (hn : 0 < n) {ψ : ℝ} {S : Finset ℝ}
    (hS : ∀ s, s ∈ S ↔ (∃ j : ℤ, s = 1 / (n : ℝ) * ((j : ℝ) + ψ)) ∧ -(1 / 2) ≤ s ∧ s < 1 / 2)
    {r : ℝ} (hr : |r| ≤ kswR1 c B)
    (hne : ∀ s ∈ S, kswModelSymbol A (kswCirc (2 * Real.pi * r)) (kswCirc (2 * Real.pi * s)) ≠ 0) :
    ∑ s ∈ S, kswPrect A r s = n * kswIntPrect A r +
      2 * Real.log ‖1 - kswCirc (2 * Real.pi * ψ) * kswU A (2 * Real.pi * r) ^ n‖ := by
  obtain ⟨hs, hdet, hg⟩ := ksw_column_hyps hc hA (2 * Real.pi * r)
  have hβ := ksw_beta_ne hc hA hr
  rw [ksw_column_sum hc hA hn hS hr hne, ← inv_pow, ksw_rootPlus_inv hβ hg,
    ksw_rootMinus_eq_conj hs hdet hβ hg]
  have : ‖1 - (kswCirc (2 * Real.pi * ψ))⁻¹ * (starRingEnd ℂ) (kswU A (2 * Real.pi * r)) ^ n‖ =
      ‖1 - kswCirc (2 * Real.pi * ψ) * kswU A (2 * Real.pi * r) ^ n‖ := by
    rw [← Complex.norm_conj]
    have hc' : (starRingEnd ℂ) (kswCirc (2 * Real.pi * ψ)) = (kswCirc (2 * Real.pi * ψ))⁻¹ := by
      rw [ksw_circ_inv]; simp only [kswCirc, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I]; congr 1; push_cast; ring
    simp [hc']
  rw [this]; ring

end

end TiltedIsing.KSWDraft

