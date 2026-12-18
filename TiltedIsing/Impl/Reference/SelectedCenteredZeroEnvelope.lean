-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredInputSeries
import all TiltedIsing.Impl.Reference.SelectedCenteredInputSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # A summable degree and bare-order envelope for the incoming words -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

private theorem norm_one_add_bounds {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    (1/2 : ℝ) ≤ ‖1+z‖ ∧ ‖1+z‖ ≤ 3/2 := by
  have hlo := norm_sub_le (1+z) z
  rw [add_sub_cancel_right, norm_one] at hlo
  have hhi := norm_add_le (1 : ℂ) z
  rw [norm_one] at hhi
  constructor <;> linarith

/-- A single ordinary word admits a cutoff-independent geometric
envelope by testing the common underlying coefficient at a comparison
coupling of at least twice the modulus and a larger degree weight.
There is one incoming field division at both couplings. -/
theorem nativeCenteredZeroWord_mass_le_of_comparison
    {f r : ℕ} (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {z z₀ γ γ₀ : ℂ} (hz : ‖z‖ ≤ 1/2) (hz₀ : ‖z₀‖ ≤ 1/2)
    (hγ₀ : γ₀ ≠ 0) (hγ : ‖γ‖ ≤ ‖γ₀‖/2)
    (ρ M : ℝ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (hbound : ENNReal.ofReal ((24*ρ)^f) *
      (((1+z₀)⁻¹ ^ (f/2) * γ₀^(r+1)) • U).variation univ ≤ ENNReal.ofReal M) :
    ENNReal.ofReal (ρ^f) * (((1+z)⁻¹ ^ (f/2) * γ^(r+1)) • U).variation univ ≤
      ENNReal.ofReal (M * (‖γ‖/‖γ₀‖) * (1/8)^f * (1/2)^r) := by
  let a₀ := (1+z₀)⁻¹ ^ (f/2) * γ₀^(r+1)
  let a := (1+z)⁻¹ ^ (f/2) * γ^(r+1)
  let b := (1+z₀) * (1+z)⁻¹
  let q := γ/γ₀
  let c := b^(f/2) * q^(r+1)
  have h₀ : 1+z₀ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le
    (norm_one_add_bounds hz₀).1)
  have hInv : ‖(1+z)⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀
      ((by norm_num : (0 : ℝ) < 1/2).trans_le (norm_one_add_bounds hz).1)]
    linarith [(norm_one_add_bounds hz).1]
  have hb : ‖b‖ ≤ 3 := by
    unfold b
    rw [norm_mul]
    exact (mul_le_mul (norm_one_add_bounds hz₀).2 hInv (norm_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  have hq : ‖q‖ ≤ 1/2 := by
    rw [show ‖q‖ = ‖γ‖ / ‖γ₀‖ from norm_div _ _, div_le_iff₀ (norm_pos_iff.mpr hγ₀)]
    linarith
  have ha : a = c * a₀ := by
    have hb' : b * (1+z₀)⁻¹ = (1+z)⁻¹ := by dsimp only [b]; field_simp
    have hq' : q * γ₀ = γ := div_mul_cancel₀ _ hγ₀
    dsimp only [a,a₀,c]
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, hb', hq']
  have hf : ‖b‖ ^ (f/2) ≤ 3^f :=
    (pow_le_pow_left₀ (norm_nonneg _) hb _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
  have hr : ‖q‖ ^ (r+1) ≤ ‖q‖ * (1/2)^r := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq _) (norm_nonneg _)
  let R := ‖q‖ * (1/8 : ℝ)^f * (1/2 : ℝ)^r
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hc : ρ^f * ‖c‖ ≤ R * (24*ρ)^f := by
    unfold c
    rw [norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ ρ^f * (3^f * (‖q‖ * (1/2)^r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hf hr (pow_nonneg (norm_nonneg _) _) (by positivity)) (pow_nonneg hρ _)
      _ = R * (24*ρ)^f := by
        have hpow : (1/8 : ℝ)^f * (24*ρ)^f = 3^f * ρ^f := by
          rw [← mul_pow, show (1/8 : ℝ) * (24*ρ) = 3*ρ by ring, mul_pow]
        unfold R
        rw [show ‖q‖ * (1/8 : ℝ)^f * (1/2 : ℝ)^r * (24*ρ)^f =
          ((1/8 : ℝ)^f * (24*ρ)^f) * (‖q‖ * (1/2 : ℝ)^r) by ring, hpow]
        ring
  change ENNReal.ofReal (ρ^f) * (a • U).variation univ ≤ _
  rw [ha, ← smul_smul, centeredVariation_smul, ← ofReal_norm, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hρ _)]
  calc
    _ ≤ ENNReal.ofReal (R * (24*ρ)^f) * (a₀ • U).variation univ :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl
    _ = ENNReal.ofReal R * (ENNReal.ofReal ((24*ρ)^f) * (a₀ • U).variation univ) := by
      rw [ENNReal.ofReal_mul hR, mul_assoc]
    _ ≤ ENNReal.ofReal R * ENNReal.ofReal M := mul_le_mul' le_rfl hbound
    _ = _ := by
      rw [← ENNReal.ofReal_mul hR]
      unfold R
      rw [show ‖q‖ = ‖γ‖/‖γ₀‖ from norm_div _ _]
      congr 1
      ring

/-- The ordinary envelope pays for every ordered color word of a
given degree and for every bare order. The kinetic sector has only
two terms. -/
theorem nativeCenteredZeroEnvelope_tsum_le (M : ℝ) :
    (∑' l : NativeCenteredZeroIndex, ENNReal.ofReal M * match l with
      | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
      | .inr _ => 1) ≤ ENNReal.ofReal M * 6 := by
  classical
  let F := {f : ℕ // 2 ≤ f ∧ Even f}
  let mass (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ n * 2
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul' le_rfl
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  have hOrd : (∑' p : Σ f : F, ℕ × (Fin f.val → Bool × Bool),
      (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1) ≤ 4 := by
    rw [ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum (fun f => ?_)).trans ((ENNReal.tsum_comp_le_tsum_of_injective
      Subtype.val_injective mass).trans_eq (by
        unfold mass
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
        norm_num))
    rw [ENNReal.tsum_prod']
    have hcard : Fintype.card (Fin f.val → Bool × Bool) = 4^f.val := by simp
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard, Nat.cast_pow, Nat.cast_ofNat]
    have h8 : ENNReal.ofReal (1/8 : ℝ) = (8 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have h2 : ENNReal.ofReal (1/2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have h4 : ENNReal.ofReal (4 : ℝ) = 4 := ENNReal.ofReal_ofNat 4
    have hfour : (4 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← h8, ← h2, ← h4, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    simp_rw [← mul_assoc, ← mul_pow, hfour, ENNReal.tsum_mul_left,
      ENNReal.tsum_geometric_two, mass]
    exact le_rfl
  have hKin : (∑' _ : ℤˣ, (1 : ℝ≥0∞)) = 2 := by
    rw [tsum_fintype]
    simp [Fintype.card_units_int]
  exact (add_le_add hOrd hKin.le).trans_eq (by norm_num)

/-- A comparison of two couplings on the same restored input family
dominates every weighted coefficient by one summable sequence. The
subtracted kinetic terms can vary with the coupling. -/
theorem nativeCenteredZeroMeasure_envelope_of_comparison
    {z z₀ γ γ₀ : ℂ} (hz : ‖z‖ ≤ 1/2) (hz₀ : ‖z₀‖ ≤ 1/2)
    (hγ₀ : γ₀ ≠ 0) (hγ : ‖γ‖ ≤ ‖γ₀‖/2)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (K K₀ : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ρ M : ℝ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (h₀ : ∀ l, ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
      (nativeCenteredZeroMeasure z₀ γ₀ U K₀ l).variation univ ≤ ENNReal.ofReal M)
    (h : ∀ l, ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) *
      (nativeCenteredZeroMeasure z γ U K l).variation univ ≤ ENNReal.ofReal (M*(‖γ‖/‖γ₀‖))) :
    ∀ l, ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) *
      (nativeCenteredZeroMeasure z γ U K l).variation univ ≤
      ENNReal.ofReal (M*(‖γ‖/‖γ₀‖)) * match l with
      | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
      | .inr _ => 1 := by
  intro l
  cases l with
  | inl p =>
    have hp := h₀ (.inl p)
    simp only [nativeCenteredZeroDegree, nativeCenteredZeroMeasure] at hp ⊢
    refine (nativeCenteredZeroWord_mass_le_of_comparison (U p.1.val p.1.property.1 p.2.2 (p.2.1+1))
      hz hz₀ hγ₀ hγ ρ M hρ hM hp).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    have h8 : ENNReal.ofReal (1/8 : ℝ) = (8 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have h2 : ENNReal.ofReal (1/2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/8),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2), h8, h2, mul_assoc]
  | inr w => simpa only [mul_one] using h (.inr w)

end TiltedIsing.Impl.Reference.Packet7R1
