-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import Mathlib.Tactic

/-! # Geometric summation on the complex history domain -/

public section
namespace TiltedIsing.Impl.RG

/-- Dyadic decay at the critical exponent r. -/
@[expose] noncomputable def criticalHistoryDecay : ℝ :=
  (2 : ℝ) ^ (-criticalHistoryExponent)

/-- The convolution in §5.4.2 [`sec:critical-flow`], preserving the slower scale decay. -/
theorem criticalBeta_memory_sum_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a < b) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 1), a ^ (j - k) * b ^ k) ≤
      (1 - a / b)⁻¹ * b ^ j := by
  have hfactor (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
      a ^ (j - k) * b ^ k = (a / b) ^ (j - k) * b ^ j := by
    have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    conv_lhs => rw [← div_mul_cancel₀ a hb.ne', mul_pow, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hkj]
  calc
    _ = ∑ k ∈ Finset.range (j + 1), (a / b) ^ (j - k) * b ^ j :=
      Finset.sum_congr rfl hfactor
    _ = (∑ k ∈ Finset.range (j + 1), (a / b) ^ k) * b ^ j := by
      rw [← Finset.sum_mul]
      congr 1
      simpa only [Nat.add_sub_cancel] using
        (Finset.sum_range_reflect (fun k => (a / b) ^ k) (j + 1))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb.le _)
      have h₀ := div_nonneg ha hb.le
      have h₁ := (div_lt_one hb).mpr hab
      rw [← tsum_geometric_of_lt_one h₀ h₁]
      exact (summable_geometric_of_lt_one h₀ h₁).sum_le_tsum _
        (fun k _ => pow_nonneg h₀ k)

/-- Summation of Proposition 5.21 [`prop:conditional-beta-comparison`] on the complex enlargement, including the
quadratic normalization drift of §5.4.2 [`sec:critical-flow`]. -/
theorem criticalBeta_complexBound_of_comparison
    {E : Type*} [NormedAddCommGroup E]
    (H : ℕ → E) (u d : ℕ → ℝ) (a b L ε δ s C B : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hδ : 0 ≤ δ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hu : ∀ k, u k ≤ L * ε * b ^ k) (hd : ∀ k, d k ≤ s * b ^ k)
    (hcomparison : ∀ j,
      ‖H j‖ ≤ C * (δ * a ^ j + ε *
        ∑ k ∈ Finset.range (j + 1), a ^ (j - k) * (u k + d k)) + B * ε ^ 2 * u j) :
    ∀ j, ‖H j‖ ≤
      (C + C * (L + 1) * (1 - a / b)⁻¹ + B * L) *
        (δ + ε ^ 2 + ε * s) * b ^ j := by
  intro j
  let M := (1 - a / b)⁻¹
  have hM : 0 ≤ M := inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one hb).mpr hab).le)
  have hsum : (∑ k ∈ Finset.range (j + 1), a ^ (j - k) * (u k + d k)) ≤
      (L * ε + s) * (M * b ^ j) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le ha hb hab j)
      (by positivity : 0 ≤ L * ε + s))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    calc
      _ ≤ a ^ (j - k) * (L * ε * b ^ k + s * b ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add (hu k) (hd k)) (pow_nonneg ha _)
      _ = _ := by ring
  have hpow : a ^ j ≤ b ^ j := pow_le_pow_left₀ ha hab.le _
  have hε2 : ε ^ 2 * (L * ε) ≤ L * ε ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ε) hL) (sub_nonneg.mpr hε₁)]
  have hd' : B * ε ^ 2 * u j ≤ B * L * ε ^ 2 * b ^ j := by
    calc
      _ ≤ B * ε ^ 2 * (L * ε * b ^ j) :=
        mul_le_mul_of_nonneg_left (hu j) (by positivity)
      _ = B * (ε ^ 2 * (L * ε)) * b ^ j := by ring
      _ ≤ _ := by
        rw [mul_assoc B L (ε ^ 2)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε2 hB) (pow_nonneg hb.le _)
  refine (hcomparison j).trans ((add_le_add
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hpow hδ)
        (mul_le_mul_of_nonneg_left hsum hε)) hC) hd').trans ?_)
  change C * (δ * b ^ j + ε * ((L * ε + s) * (M * b ^ j))) +
    B * L * ε ^ 2 * b ^ j ≤
    (C + C * (L + 1) * M + B * L) * (δ + ε ^ 2 + ε * s) * b ^ j
  apply le_trans (le_of_eq (show _ =
    (C * δ + C * L * M * ε ^ 2 + C * M * (ε * s) + B * L * ε ^ 2) * b ^ j by ring))
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb.le _)
  have h₀ : 0 ≤ C * (ε ^ 2) := by positivity
  have h₁ : 0 ≤ C * (ε * s) := by positivity
  have h₂ : 0 ≤ C * (L + 1) * M * δ := by positivity
  have h₃ : 0 ≤ C * M * (ε ^ 2) := by positivity
  have h₄ : 0 ≤ C * L * M * (ε * s) := by positivity
  have h₅ : 0 ≤ B * L * δ := by positivity
  have h₆ : 0 ≤ B * L * (ε * s) := by positivity
  nlinarith

/-- The two engineering propagation factors in §5.4.2 [`sec:critical-flow`]
produce a complex normalization drift of order |z|‖q‖. -/
theorem criticalComplexQuadraticDrift_norm_le
    (z : ℂ) (q : (Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ)) (hz : ‖z‖ ≤ 1 / 2) :
    ‖((2 / (1 + z) - 2) • q.1, (1 / (1 + z) - 1) • q.2)‖ ≤ 4 * ‖z‖ * ‖q‖ := by
  have hζ : (1 / 2 : ℝ) ≤ ‖1 + z‖ := by
    have ht := norm_sub_le (1 + z) z
    rw [add_sub_cancel_right, norm_one] at ht
    linarith
  have hζ₀ : (1 + z : ℂ) ≠ 0 := by
    exact norm_ne_zero_iff.mp (by linarith)
  have hscalar : ‖(1 / (1 + z) - 1 : ℂ)‖ ≤ 2 * ‖z‖ := by
    rw [show (1 / (1 + z) - 1 : ℂ) = -z / (1 + z) by field_simp; ring,
      norm_div, norm_neg]
    apply (div_le_iff₀ (by linarith : 0 < ‖(1 + z : ℂ)‖)).mpr
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hζ)]
  have hscalar₂ : ‖(2 / (1 + z) - 2 : ℂ)‖ ≤ 4 * ‖z‖ := by
    rw [show (2 / (1 + z) - 2 : ℂ) = 2 * (1 / (1 + z) - 1) by
      simp only [div_eq_mul_inv]; ring, norm_mul]
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [htwo]
    linarith
  rw [Prod.norm_def, max_le_iff]
  constructor
  · apply (norm_smul_le _ _).trans
    exact mul_le_mul hscalar₂ (le_max_left _ _) (norm_nonneg _) (by positivity)
  · apply (norm_smul_le _ _).trans
    exact mul_le_mul (hscalar.trans (by linarith [norm_nonneg z] : 2 * ‖z‖ ≤ 4 * ‖z‖))
      (le_max_right _ _) (norm_nonneg _) (by positivity)

/-- The decay used in the complex comparison is reciprocal to the
weight defining the quadratic history ball. -/
theorem criticalHistoryDecay_pow (k : ℕ) :
    criticalHistoryDecay ^ k = (criticalFlowHistoryWeight k)⁻¹ := by
  rw [criticalFlowHistoryWeight, criticalHistoryDecay,
    Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), inv_pow]

/-- §5.4.2 [`sec:critical-flow`] for the concrete complex recursion, conditional on the
complex version of the marked comparison with the normalization drift.
Both the comparison premise and the conclusion read the mass in the
outgoing half-chart units.
The domain has bounded quartics and there is no increment hypothesis. -/
theorem sourceCriticalComplexNonreferenceBeta_le_of_markedComparison
    (D : AdaptedInfraredCutoffData) (V₀ : JetKernel D.shell.p)
    (L ε δ C B : ℝ) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (d : ℕ → ℝ) (hd : ∀ k, d k ≤ infraredScale D.shell 0 * criticalHistoryDecay ^ k)
    (hmarked : ∀ (H : SourceCriticalComplexHistory), H.InDomain (L * ε) →
      ∀ j, let a := (2 : ℝ) ^ (-(3 / 4 : ℝ))
      ‖sourceCriticalComplexNonreferenceBeta D V₀ H j‖ ≤
        C * (δ * a ^ j + ε * ∑ k ∈ Finset.range (j + 1),
          a ^ (j - k) * (‖H.q k‖ + d k)) + B * ε ^ 2 * ‖H.q j‖) :
    ∀ (H : SourceCriticalComplexHistory), H.InDomain (L * ε) → ∀ j,
      ‖sourceCriticalComplexNonreferenceBeta D V₀ H j‖ ≤
        (C + C * (L + 1) * (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)) / criticalHistoryDecay)⁻¹ + B * L) *
          (δ + ε ^ 2 + ε * infraredScale D.shell 0) * criticalHistoryDecay ^ j := by
  intro H hH
  have hu (k : ℕ) : ‖H.q k‖ ≤ L * ε * criticalHistoryDecay ^ k := by
    rw [criticalHistoryDecay_pow, ← div_eq_mul_inv]
    have hp : 0 < criticalFlowHistoryWeight k :=
      pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
    exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hH.1 k)
  apply criticalBeta_complexBound_of_comparison _ (fun k => ‖H.q k‖) d
    _ _ L ε δ (infraredScale D.shell 0) C B (by positivity) (by unfold criticalHistoryDecay; positivity)
    _ hL hε hε₁ hδ _ hC hB hu hd (hmarked H hH)
  · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (by norm_num [criticalHistoryExponent] : -(3 / 4 : ℝ) < -criticalHistoryExponent)
  · exact (div_pos D.shell.dStar.property (by positivity) :
      0 < infraredScale D.shell 0).le

end TiltedIsing.Impl.RG
