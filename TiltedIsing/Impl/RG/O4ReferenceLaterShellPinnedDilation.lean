-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceLaterShellDilation
public import TiltedIsing.Impl.RG.O4ReferenceLaterShellFourierDilation
public import TiltedIsing.Impl.RG.O4ReferenceLaterShellPinnedPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import Mathlib.Tactic

/-! # Rescale pinned coefficients before the next absorbed shell -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A balanced degree-`2n` coefficient in the new units: halve the
lift coordinates and multiply by the engineering factor. -/
@[expose] noncomputable def o4PinnedCoefficient_dilate
    {n q : ℕ} (μ : VectorMeasure ((Fin (n+n) ⊕ Fin q) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin (n+n) ⊕ Fin q) → ℝ × ℝ) ℂ :=
  (4 * (1/2 : ℝ)^n) • μ.map (fun x i => (1/2 : ℝ) • x i)

private theorem o4TorusSteinerWeight_period_congr {I : Type} [Fintype I]
    (S R : ℝ) [Fact (0 < S)] [Fact (0 < R)] (e : S = R) (κ : ℝ) :
    referenceUV_torusSteinerWeight (I := I) S κ = referenceUV_torusSteinerWeight R κ := by
  subst R
  rfl

private theorem o4PinnedCoefficient_half_mass_le
    {I : Type} [Fintype I] [Nonempty I]
    (S : ℝ) (hS : 0 < S) [Fact (0 < S)] [Fact (0 < S/2)]
    (κ : ℝ) (hκ : 0 ≤ κ) (μ : VectorMeasure (I → ℝ × ℝ) ℂ) :
    (∫⁻ y, referenceUV_torusSteinerWeight (S/2) κ y
      ∂(μ.map (fun x i => (1/2 : ℝ) • x i)).variation) ≤
      ∫⁻ y, referenceUV_torusSteinerWeight S κ y ∂μ.variation := by
  have hR : 0 < 2*(S/2) := mul_pos two_pos (div_pos hS two_pos)
  letI : Fact (0 < 2*(S/2)) := ⟨hR⟩
  have hEq : 2*(S/2) = S := by ring
  have hWeight := o4TorusSteinerWeight_period_congr (I := I) (2*(S/2)) S hEq κ
  have H := o4TorusSteinerVariation_dilate_le (S/2) 2 (div_pos hS two_pos)
    (show (1 : ℝ) ≤ 2 by norm_num) κ hκ μ
  dsimp only at H
  simpa only [inv_eq_one_div, hWeight] using H

/-- The new coefficient costs at most the engineering factor in the
weighted norm. The same Steiner decay parameter serves both charts. -/
theorem o4PinnedCoefficient_dilate_mass_le
    {n q : ℕ} (S : ℝ) (hS : 0 < S) [Fact (0 < S)] [Fact (0 < S/2)]
    [Nonempty (Fin (n+n) ⊕ Fin q)] (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : VectorMeasure ((Fin (n+n) ⊕ Fin q) → ℝ × ℝ) ℂ) :
    (∫⁻ y, referenceUV_torusSteinerWeight (S/2) κ y ∂(o4PinnedCoefficient_dilate μ).variation) ≤
      ENNReal.ofReal (4 * (1/2 : ℝ)^n) *
        ∫⁻ y, referenceUV_torusSteinerWeight S κ y ∂μ.variation := by
  let c : ℝ := 4 * (1/2 : ℝ)^n
  have hn : 0 ≤ c := by unfold c; positivity
  change (∫⁻ y, referenceUV_torusSteinerWeight (S/2) κ y
    ∂(c • μ.map (fun x i => (1/2 : ℝ) • x i)).variation) ≤ _
  rw [VectorMeasure.variation_smul, lintegral_smul_measure]
  change ‖c‖ₑ * _ ≤ ENNReal.ofReal c * _
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hn]
  exact mul_le_mul' le_rfl (o4PinnedCoefficient_half_mass_le S hS κ hκ μ)

/-- For a translation-character test, one factor four per retained
field combines with the reduced Haar area and the pinned scaling
factor. The net factor is eight per black–white pair, as required by
the original Fourier exterior normalization. -/
theorem o4PinnedCoefficient_dilate_pair
    {n q : ℕ} (S : ℝ) (hS : 0 < S) [Fact (0 < S)] [Fact (0 < S/2)]
    (μ : VectorMeasure ((Fin (n+n) ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (T U : ((Fin (n+n) ⊕ Fin q) → ℝ × ℝ) → ℂ)
    (hT : Measurable T) (hU : Measurable U) (A B : ℝ)
    (hA : ∀ x, ‖T x‖ ≤ A) (hB : ∀ x, ‖U x‖ ≤ B)
    (hTinv : ∀ x t a, T (fun i => x i + t + referenceUV_imageDisplacement S (a i)) =
      referenceUV_liftSign a * T x)
    (hUinv : ∀ x t a, U (fun i => x i + t + referenceUV_imageDisplacement (S/2) (a i)) =
      referenceUV_liftSign a * U x)
    (hTU : ∀ x, U (fun i => (1/2 : ℝ) • x i) = 4^(n+n) * T x) :
    (∫ᵛ y, U y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_restoreCoefficient (S/2) (o4PinnedCoefficient_dilate μ)]) =
      8^n * ∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient S μ] := by
  let δ := fun (x : (Fin (n+n) ⊕ Fin q) → ℝ × ℝ) i => (1/2 : ℝ) • x i
  have hδ : Measurable δ := Measurable.of_eval fun i =>
    (measurable_pi_apply i).const_smul (1/2 : ℝ)
  haveI : IsFiniteMeasure (o4PinnedCoefficient_dilate μ).variation := by
    unfold o4PinnedCoefficient_dilate
    rw [VectorMeasure.variation_smul]
    infer_instance
  let M := ContinuousLinearMap.mul ℝ ℂ
  rw [o4RestoredPinnedCoefficient_pair (S/2) (div_pos hS two_pos) _ U hU B hB hUinv,
    o4RestoredPinnedCoefficient_pair S hS μ T hT A hA hTinv]
  change (((S/2 : ℝ) : ℂ)^2) * (∫ᵛ y, U y
    ∂[M; (4 * (1/2 : ℝ)^n) • μ.map δ]) = _
  rw [VectorMeasure.integral_smul_vectorMeasure]
  have hi : μ.Integrable (U ∘ δ) := Integrable.of_bound (hU.comp hδ).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => hB (δ x))
  rw [VectorMeasure.integral_map hδ hU.aestronglyMeasurable hi]
  have hTest : U ∘ δ = fun y => 4^(n+n) * T y := funext hTU
  change _ * ((4 * (1/2 : ℝ)^n) • ∫ᵛ y, (U ∘ δ) y ∂[M; μ]) = _
  rw [hTest]
  rw [referenceUV_pair_const_mul μ T
    (Integrable.of_bound hT.aestronglyMeasurable A (Filter.Eventually.of_forall hA))]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_inv, div_eq_mul_inv, one_mul]
  have he := o4PinnedCoefficient_half_factor n
  have harea : ((2 : ℂ)⁻¹)^2 = 1/4 := by norm_num
  rw [mul_pow (S : ℂ), harea]
  calc
    _ = ((1/4 : ℂ) * 4^(n+n) * (4 * (1/2)^n)) *
      (S : ℂ)^2 * (∫ᵛ y, T y ∂[M; μ]) := by
      simp only [div_eq_mul_inv, one_mul]
      ring
    _ = _ := by rw [he, mul_assoc]

end TiltedIsing.Impl.RG
