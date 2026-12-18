-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumChartCorrection
import Mathlib.Tactic

/-! # A mixed quotient chart at fixed complete degree and colour -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem vacuumBranching_derivative_le (Λ M : ℝ) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hsmall : Λ * M ≤ 1) (r : ℕ) :
    witnessLastModeVacuumBranching Λ r * ((r + 1 : ℕ) * M ^ r) ≤ (1 / 2 : ℝ) ^ r := by
  by_cases hr : r = 0
  · simp [hr, witnessLastModeVacuumBranching]
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hp : (Λ * M) ^ r ≤ 1 := pow_le_one₀ (mul_nonneg hΛ hM) hsmall
  have hrec : 1 / (r : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hr₁
  have hhalf : (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ r := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  rw [witnessLastModeVacuumBranching, ite_eq_right hr]
  calc
    _ = (1 / (r : ℝ)) * (Λ * M) ^ r * (1 / 2 : ℝ) ^ (r + 1) := by
      rw [mul_pow]
      have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    _ ≤ 1 * 1 * (1 / 2 : ℝ) ^ (r + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hrec hp (pow_nonneg (mul_nonneg hΛ hM) _) zero_le_one) (by positivity)
    _ ≤ _ := by simpa only [one_mul] using hhalf

/-- The summed vacuum correction on the actual grid costs the chart
error times the scale squared and the volume. The estimate keeps
the common zero-source covariance and projection. -/
theorem witnessLastMode_gridVacuumCorrection_sum_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ z, ‖θ z‖ = 1) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram Λ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (Proj : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (u e : FiniteVolumeJetChart Γ) (hsmall : Λ * (‖u‖ + ‖e‖) ≤ 1)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0)
    (hue : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s (u + e) k α x = 0) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let V : ℝ := Fintype.card Q[Γ]
    let T (v : FiniteVolumeJetChart Γ) (r : ℕ) :=
      grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C Proj
        (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s v) (r + 1))
    Summable (fun r => ‖T (u + e) r - T u r‖) ∧
    ‖∑' r, (T (u + e) r - T u r)‖ ≤ 2 * V * (s ^ 2 * ‖e‖) := by
  intro τ J hJ hA hB hline C vol T
  have hvol : 0 ≤ vol := Nat.cast_nonneg _
  have hτ (w : Fin 2) (z : ℤ × ℤ) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z * θ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hpoint (r : ℕ) : ‖T (u + e) r - T u r‖ ≤ (vol * (s ^ 2 * ‖e‖)) * (1 / 2 : ℝ) ^ r := by
    let F := witnessLastModeVacuumChartOrder Γ τ g κ ρ s cGram d (r := r)
    have hU : T u r = (vol : ℂ) * F (fun _ => u) := by
      simpa only [T, C, τ, F, witnessLastModeVacuumChartOrder, vol, Complex.ofReal_natCast] using
        witnessLastMode_gridVacuumOrder_eq_colour_histories Γ p θ hθ g grid site κ ρ s cGram
          hρ hs hGram Proj u hu r
    have hUE : T (u + e) r = (vol : ℂ) * F (fun _ => u + e) := by
      simpa only [T, C, τ, F, witnessLastModeVacuumChartOrder, vol, Complex.ofReal_natCast] using
        witnessLastMode_gridVacuumOrder_eq_colour_histories Γ p θ hθ g grid site κ ρ s cGram
          hρ hs hGram Proj (u + e) hue r
    rw [hU, hUE, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvol]
    have h := witnessLastMode_vacuumChartOrder_correction_le Γ τ g hτ κ ρ s cGram Λ hκ hρ hs hGram.le
      hΛ hreserve A B hJ hA hB hline d r u e
    refine (mul_le_mul_of_nonneg_left h hvol).trans ?_
    calc
      _ = (vol * (s ^ 2 * ‖e‖)) *
          (witnessLastModeVacuumBranching Λ r * ((r + 1 : ℕ) * (‖u‖ + ‖e‖) ^ r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (vacuumBranching_derivative_le Λ (‖u‖ + ‖e‖) hΛ (by positivity) hsmall r)
        (by positivity)
  have hmajor : Summable (fun r => (vol * (s ^ 2 * ‖e‖)) * (1 / 2 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have he := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨he, (norm_tsum_le_tsum_norm he).trans ((he.tsum_le_tsum hpoint hmajor).trans_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

end TiltedIsing.Impl.Transfer
