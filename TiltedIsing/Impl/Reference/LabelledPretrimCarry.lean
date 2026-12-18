-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNorm
import Mathlib.Tactic

/-! # Irrelevant carry with the incoming spatial weight -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Under the inverse-divisor guard, the uncontracted irrelevant
coefficient has a (3/5) pretrim carry. The spatial weight is the
same on both sides, so the localization moments retain the whole
half-radius spatial reserve. The dimensional gain includes the source
degree. -/
theorem nativeLabelled_pretrimCarry_le
    {f m : ℕ} (hf : Even f) (dirs : Fin f → List (Fin 2))
    (hirr : 3 ≤ f/2 + (ordinaryJetOrder dirs + m))
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (hρ : 0 ≤ ρ) (hR : 0 < R)
    (ζ : ℂ) (hζ : ‖ζ‖ ≤ 17/16)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ ρ (R/2) R dirs (ζ^(f/2) • μ) ≤
      (3/5 : ℝ≥0∞) * nativeJetMass T κ ρ R R dirs μ := by
  let k := f/2
  let l := ordinaryJetOrder dirs + m
  let F (r : ℝ) := ρ^f * (Real.sqrt r)^f * r^l / r^2
  have hF (r : ℝ) (hr : 0 ≤ r) : (Real.sqrt r)^f = r^k := by
    obtain ⟨n, hn⟩ := hf
    have hf' : f = 2*n := by omega
    have hk : k = n := by dsimp only [k]; omega
    rw [hf', hk, pow_mul, Real.sq_sqrt hr]
  have hdim : F (R/2) * ‖ζ‖^k =
      (4 * (‖ζ‖/2)^k * (1/2)^l) * F R := by
    dsimp only [F]
    rw [hF (R/2) (by positivity), hF R hR.le]
    simp only [div_pow, one_pow]
    field_simp [pow_ne_zero 2 hR.ne']
    ring
  have hcarry : 4 * (‖ζ‖/2)^k * (1/2)^l ≤ 3/5 := by
    have hk : (‖ζ‖/2)^k ≤ (17/32 : ℝ)^k :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hl : (1/2 : ℝ)^l ≤ (17/32 : ℝ)^l :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc
      _ ≤ 4 * (17/32 : ℝ)^k * (17/32 : ℝ)^l :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hl (by positivity) (by positivity)
      _ = 4 * (17/32 : ℝ)^(k+l) := by rw [pow_add]; ring
      _ ≤ 4 * (17/32 : ℝ)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hirr)
          (by norm_num)
      _ ≤ _ := by norm_num
  have hcoeff : ENNReal.ofReal (F (R/2)) * ‖ζ ^ k‖ₑ ≤
      (3/5 : ℝ≥0∞) * ENNReal.ofReal (F R) := by
    have hFR : 0 ≤ F R := by dsimp only [F]; positivity
    rw [← ofReal_norm, norm_pow, ← ENNReal.ofReal_mul (by dsimp only [F]; positivity), hdim]
    have h3 : ENNReal.ofReal (3/5 : ℝ) = 3/5 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 5)]
      norm_num
    rw [← h3, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcarry hFR)
  change ENNReal.ofReal (F (R/2)) *
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun i => R • x i) ∂(ζ^k • μ).variation) ≤
    (3/5 : ℝ≥0∞) *
      (ENNReal.ofReal (F R) * ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun i => R • x i) ∂μ.variation)
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul' hcoeff le_rfl

/-- The pretrim carry in the ordinary sector. -/
theorem ordinaryLabelled_pretrimCarry_le
    {f : ℕ} (hf : Even f) (dirs : Fin f → List (Fin 2))
    (hirr : 3 ≤ f/2 + ordinaryJetOrder dirs)
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (hρ : 0 ≤ ρ) (hR : 0 < R)
    (ζ : ℂ) (hζ : ‖ζ‖ ≤ 17/16)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    ordinaryJetMass T κ ρ (R/2) R dirs (ζ^(f/2) • μ) ≤
      (3/5 : ℝ≥0∞) * ordinaryJetMass T κ ρ R R dirs μ := by
  simpa only [nativeJetMass_zeroSources, Nat.add_zero] using
    nativeLabelled_pretrimCarry_le (m := 0) hf dirs (by simpa only [Nat.add_zero] using hirr)
      T κ ρ R hρ hR ζ hζ μ

end TiltedIsing.Impl.Reference.Packet7R1
