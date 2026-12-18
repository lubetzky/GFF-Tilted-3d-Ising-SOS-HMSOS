-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlanePositiveCutoff
public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import Mathlib.Tactic

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- The unnormalized positive-order cutoff estimate supplies the
centered cutoff premise after spending its degree and coupling radii.
The first coupling factor remains outside the order sum. -/
theorem wardFixedPlane_positiveCutoff_of_radiusMass
    (T κ ρ σ R K b J w L : ℝ) [Fact (0 < T)] (g z γ : ℂ)
    (hρ : 0 ≤ ρ) (hb : 1 ≤ b) (hσ : ρ*b ≤ σ)
    (hz : ‖(1+z)⁻¹‖ ≤ b^2) (hγ : ‖γ‖ ≤ R) (hg : ‖γ‖ ≤ K*‖g‖)
    (A B : ℕ → (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let V (n f : ℕ) := if hf : 2 ≤ f then
      ∑' r : ℕ, ENNReal.ofReal (R^r) *
        ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
          ∂(A n f hf β (r+1)-B n f hf β (r+1)).variation)
      else 0
    let D (n f : ℕ) := if hf : 2 ≤ f then
      ∑' r : ℕ, ‖(1+z)⁻¹ ^ (f/2) * γ^(r+1)‖ₑ *
        ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
          ∂(A n f hf β (r+1)-B n f hf β (r+1)).variation)
      else 0
    (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal (σ^f) * V n f) ≤
      ENNReal.ofReal (J*Real.exp (-w*Real.sqrt L))) →
    (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal (ρ^f) * D n f) ≤
      ENNReal.ofReal ((K*J)*‖g‖*Real.exp (-w*Real.sqrt L))) := by
  classical
  intro V D hV
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hR : 0 ≤ R := (norm_nonneg _).trans hγ
  have hσ₀ : 0 ≤ σ := (mul_nonneg hρ hb₀).trans hσ
  have hKg : 0 ≤ K*‖g‖ := (norm_nonneg _).trans hg
  have hNorm (f r : ℕ) :
      ENNReal.ofReal (ρ^f) * ‖(1+z)⁻¹ ^ (f/2) * γ^(r+1)‖ₑ ≤
      ENNReal.ofReal (K*‖g‖) * (ENNReal.ofReal (σ^f) * ENNReal.ofReal (R^r)) := by
    have hDegree : ρ^f * ‖(1+z)⁻¹‖^(f/2) ≤ σ^f := by
      calc
        _ ≤ ρ^f * (b^2)^(f/2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (pow_nonneg hρ _)
        _ ≤ ρ^f * b^f := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by omega)) (pow_nonneg hρ _)
        _ = (ρ*b)^f := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hρ hb₀) hσ _
    have hOrder : ‖γ‖^(r+1) ≤ R^r * (K*‖g‖) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hγ _) hg (norm_nonneg _)
        (pow_nonneg hR _)
    rw [← ofReal_norm, norm_mul, norm_pow, norm_pow, ← ENNReal.ofReal_mul (pow_nonneg hρ _),
      ← ENNReal.ofReal_mul (pow_nonneg hσ₀ _), ← ENNReal.ofReal_mul hKg]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (ρ^f * ‖(1+z)⁻¹‖^(f/2)) * ‖γ‖^(r+1) := by ring
      _ ≤ σ^f * (R^r * (K*‖g‖)) :=
        mul_le_mul hDegree hOrder (pow_nonneg (norm_nonneg _) _) (pow_nonneg hσ₀ _)
      _ = _ := by ring
  filter_upwards [hV] with n hn
  calc
    _ ≤ ∑' f, ENNReal.ofReal (K*‖g‖) * (ENNReal.ofReal (σ^f) * V n f) := by
      refine ENNReal.tsum_le_tsum fun f => ?_
      by_cases hf : 2 ≤ f
      · simp only [D, V, dite_eq_left hf, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun r => ?_
        rw [← mul_assoc (ENNReal.ofReal (ρ^f)), ← mul_assoc (ENNReal.ofReal (σ^f)),
          ← mul_assoc (ENNReal.ofReal (K*‖g‖))]
        exact mul_le_mul' (hNorm f r) le_rfl
      · simp [D, V, hf]
    _ = ENNReal.ofReal (K*‖g‖) * ∑' f, ENNReal.ofReal (σ^f) * V n f :=
      ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (K*‖g‖) * ENNReal.ofReal (J*Real.exp (-w*Real.sqrt L)) :=
      mul_le_mul' le_rfl hn
    _ = _ := by rw [← ENNReal.ofReal_mul hKg]; congr 1; ring

open TiltedIsing.Impl.Reference Packet7R1

/-- The selected chart supplies the normalization guards uniformly
before the coupling and period are chosen. -/
theorem selectedWardFixedPlane_positiveCutoff_of_radiusMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ R : ℝ) (hρ : 0 ≤ ρ) (hR : 0 < R) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    ∀ (L κ J w : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := (packet7InitialRadius D/2)*L
      let z := nativeStepRatio D g 0
      let γ := g / ((packet7C3Parameters D).discriminant : ℂ)
      letI : Fact (0 < T) := ⟨mul_pos ((packet7C3SelectedChart_gaussianWidth_mem_compact P i).1.trans_le
        (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1) hL⟩
      ∀ (A B : ℕ → (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
      let V (n f : ℕ) := if hf : 2 ≤ f then
        ∑' r : ℕ, ENNReal.ofReal (R^r) *
          ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
            ∂(A n f hf β (r+1)-B n f hf β (r+1)).variation)
        else 0
      let M (n f : ℕ) := if hf : 2 ≤ f then
        ∑' r : ℕ, ‖(1+z)⁻¹ ^ (f/2) * γ^(r+1)‖ₑ *
          ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
            ∂(A n f hf β (r+1)-B n f hf β (r+1)).variation)
        else 0
      (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * V n f) ≤
        ENNReal.ofReal (J*Real.exp (-w*Real.sqrt L))) →
      (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal (ρ^f) * M n f) ≤
        ENNReal.ofReal ((J/(s.val^2))*‖g‖*Real.exp (-w*Real.sqrt L))) := by
  obtain ⟨d, C, hd, _, hz⟩ := selectedNativeUV_kinetic_le P
  have hs : 0 < s.val^2 := pow_pos s.property 2
  refine ⟨min d (R*s.val^2), lt_min hd (mul_pos hR hs), ?_⟩
  intro i g hg L κ J w hL D T z γ A B V M
  have hγ : ‖γ‖ ≤ ‖g‖ / s.val^2 := by
    dsimp only [γ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg
      (packet7C3Parameters D).discriminant_pos'.le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hs
      (packet7W4_selectedChart_discriminant_ge P i)
  have hR' : ‖γ‖ ≤ R :=
    hγ.trans ((div_lt_iff₀ hs).mpr (hg.trans_le (min_le_right _ _))).le
  have hzg := (hz i g (hg.trans_le (min_le_left _ _))).2.1
  have hz' : ‖(1+z)⁻¹‖ ≤ (2 : ℝ)^2 :=
    (inverseRatio_norm_le_two hzg).trans (by norm_num)
  have hKg : ‖γ‖ ≤ (s.val^2)⁻¹*‖g‖ := hγ.trans_eq (by rw [div_eq_inv_mul])
  convert wardFixedPlane_positiveCutoff_of_radiusMass T κ ρ (ρ*2) R (s.val^2)⁻¹
    2 J w L g z γ hρ (by norm_num) le_rfl hz' hR' hKg A B using 1
  rw [div_eq_inv_mul]

end TiltedIsing.Impl.RG.Weak51.WardMerger
