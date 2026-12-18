-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSampledJointWords

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG Weak51.FiniteWindow

/-- A reserve of eight in the degree weight turns the period-uniform
Ward joint UV budget into a summable bound on its individual words.
Four pays for the color choices and the remaining factor gives a
geometric sum over degrees. -/
theorem wardJointSeed_has_commonMajorant_of_degreeReserve
    (κ ρ : ℝ) (B : ℝ≥0∞) (hB : B < ⊤)
    (U : (l : Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, Fin f.val → Bool × Bool) →
      {T : ℝ // 1 ≤ T} → VM l.1.val 2)
    (hMass : ∀ T : {T : ℝ // 1 ≤ T},
      letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
      (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then ENNReal.ofReal ((8*ρ)^f) * ∑ β, ∫⁻ x,
        referenceUV_torusSteinerWeight T.val κ x ∂(U ⟨⟨f,hf⟩,β⟩ T).variation else 0) ≤ B) :
    let I := Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, Fin f.val → Bool × Bool
    ∃ M : I → ℝ≥0∞, (∑' l, M l) ≤ 2 * B ∧ (∑' l, M l) < ⊤ ∧
      ∀ T : {T : ℝ // 1 ≤ T}, ∀ l : I,
        letI : Fact (0 < 1*T.val) := ⟨by rw [one_mul]; exact zero_lt_one.trans_le T.property⟩
        nativeJetMass T.val κ ρ 1 1 (fun _ => []) (U l T) ≤ M l := by
  classical
  intro I
  let M : I → ℝ≥0∞ := fun l => (8 : ℝ≥0∞)⁻¹ ^ l.1.val * B
  have hSum : (∑' l, M l) ≤ 2 * B := by
    rw [ENNReal.tsum_sigma']
    simp only [M, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    have hTerm (f : {f : ℕ // 2 ≤ f ∧ Even f}) :
        (((2*2 : ℕ)^f.val : ℕ) : ℝ≥0∞) * ((8 : ℝ≥0∞)⁻¹ ^ f.val * B) =
          (2 : ℝ≥0∞)⁻¹ ^ f.val * B := by
      push_cast
      rw [← mul_assoc, ← mul_pow]
      congr 2
      calc
        _ = ENNReal.ofReal (4 * (8 : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
            ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
        _ = _ := by
          rw [show 4 * (8 : ℝ)⁻¹ = 2⁻¹ by norm_num,
            ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
    simp only [hTerm]
    calc
      _ ≤ ∑' f : ℕ, (2 : ℝ≥0∞)⁻¹ ^ f * B := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
      _ = 2 * B := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  refine ⟨M, hSum, hSum.trans_lt (ENNReal.mul_lt_top (by norm_num) hB), ?_⟩
  intro T l
  obtain ⟨⟨f,hf⟩,β⟩ := l
  letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
  let A (γ : Fin f → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight T.val κ x ∂(U ⟨⟨f,hf⟩,γ⟩ T).variation
  have hF := (ENNReal.le_tsum (f := fun n : ℕ => if hn : 2 ≤ n ∧ Even n then
      ENNReal.ofReal ((8*ρ)^n) * ∑ γ, ∫⁻ x, referenceUV_torusSteinerWeight T.val κ x
        ∂(U ⟨⟨n,hn⟩,γ⟩ T).variation else 0) f).trans (hMass T)
  rw [dif_pos hf] at hF
  change ENNReal.ofReal ((8*ρ)^f) * (∑ γ, A γ) ≤ B at hF
  have hβ : A β ≤ ∑ γ, A γ :=
    Finset.single_le_sum (f := A) (fun _ _ => zero_le) (Finset.mem_univ β)
  have h := (mul_le_mul' le_rfl hβ).trans hF
  simp only [nativeJetMass, one_mul, one_smul, Real.sqrt_one, one_pow, mul_one, div_one, M]
  change ENNReal.ofReal (ρ^f) * A β ≤ _
  have hFactor : (8 : ℝ≥0∞)⁻¹ ^ f * ENNReal.ofReal ((8*ρ)^f) = ENNReal.ofReal (ρ^f) := by
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) _),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 8),
      ← mul_assoc, ← mul_pow, show ENNReal.ofReal 8 = (8 : ℝ≥0∞) by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  rw [← hFactor, mul_assoc]
  exact mul_le_mul' le_rfl h

end TiltedIsing.Impl.Reference.Packet7R1
