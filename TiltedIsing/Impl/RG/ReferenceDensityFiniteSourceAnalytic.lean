-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityCharacterAnalytic
public import TiltedIsing.Impl.RG.ReferenceDensitySourcePolarization
import TiltedIsing.Impl.RG.ReferenceDensityFullBubbleBound
import TiltedIsing.Impl.RG.ReferenceDensityPolarizedTransferLimit
import TiltedIsing.Impl.RG.ReferenceDensityAnalyticExtension
import Mathlib.Tactic

/-! # Finite Fourier tests on the coupling domain -/

public section

open Filter MeasureTheory Set
open scoped Topology BigOperators NNReal

namespace TiltedIsing.Impl.RG

/-- Higher connected density coefficients paired against the full finite
Fourier source insertions vanish in the fixed-volume UV limit on the
common coupling disc, conditional on the variation bounds. -/
theorem referenceDensityHigherFiniteSource_tendsto_zero_of_pairwiseVariation
    {m : ℕ} (hm : 3 ≤ m) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (heven : ∀ z, v (-z) = v z)
    (J : Fin m → ReferenceDensityTorusSource) (a s : Fin m)
    (hs : ∀ x ∈ J s, x.momentum ≠ 0)
    (R : ℝ≥0) (hR : 0 < R) (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    let h := referenceDensityTorusIRScaleIndex L - 1
    let K := fun n : ℕ => (h + (n : ℤ)).toNat
    let μ := fun (χ : Fin m → Bool) n r => referenceUV_torusCoefficient (r := r) L hL v χ
      (Fin.elim0 : Fin 0 → Bool × Bool) (K n) h n (Sum.inr a)
    let vHat := fun q => ∫ z, v z * referenceDensityTorusCharacter L q z
    Summable (fun p => ‖vHat p‖) →
    (∀ χ n r, (μ χ n r).variation.real univ * (R : ℝ)^r ≤ A) →
    (∀ χ n n' r, n ≤ n' →
      (μ χ n' r - μ χ n r).variation.real univ * (R : ℝ)^r ≤ A * θ^n) →
    TendstoLocallyUniformlyOn
      (fun n (g : ℂ) => ∑' r, referenceDensityTorusPolarizedCoefficient L hL (K n) vHat J r * g^r)
      0 atTop (Metric.ball (0 : ℂ) R) := by
  classical
  intro h K μ vHat hvHat hbase hdiff
  letI (r : ℕ) : Nonempty (Fin (r+m)) := ⟨a.natAdd r⟩
  let I := (i : Fin m) → {x // x ∈ J i}
  let χ (x : I) (j : Fin m) := (x j).val.chirality
  let p (x : I) (j : Fin m) := (x j).val.momentum
  let f (x : I) := referenceDensityLiftedSourceCharacter L (p x)
  let S (x : I) := (∏ j, (x j).val.coefficient) *
    ((if ∑ j, p x j = 0 then (L : ℂ)^2 else 0) *
      (((L : ℂ)^2)^m)⁻¹ * (m.factorial : ℂ) * (-1 : ℂ)^m)
  let V (x : I) n r := μ (χ x) n r
  let B (x : I) (η : VectorMeasure ((Fin 0 ⊕ Fin m) → ℝ × ℝ) ℂ) :=
    (∫ᵛ z, (f x z).re ∂•η) + Complex.I * ∫ᵛ z, (f x z).im ∂•η
  let c (n r : ℕ) := ∑ x : I, S x * B x (V x n r)
  let C : ℝ := ∑ x : I, ‖S x‖
  letI (x : I) (n r : ℕ) : IsFiniteMeasure (V x n r).variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v (χ x) Fin.elim0 (K n) h n (Sum.inr a)
  have hf (x : I) (z) : ‖f x z‖ ≤ 1 := (referenceDensityLiftedSourceCharacter_norm L (p x) z).le
  have hRe (x : I) (n r : ℕ) : (V x n r).Integrable (fun z => (f x z).re) :=
    (integrable_const (1 : ℝ)).mono'
      (referenceDensityLiftedSourceCharacter_re_measurable L (p x)).aestronglyMeasurable
      (Eventually.of_forall fun z => (Complex.abs_re_le_norm _).trans (hf x z))
  have hIm (x : I) (n r : ℕ) : (V x n r).Integrable (fun z => (f x z).im) :=
    (integrable_const (1 : ℝ)).mono'
      (referenceDensityLiftedSourceCharacter_im_measurable L (p x)).aestronglyMeasurable
      (Eventually.of_forall fun z => (Complex.abs_im_le_norm _).trans (hf x z))
  have hp (r : ℕ) (W : I → VectorMeasure ((Fin 0 ⊕ Fin m) → ℝ × ℝ) ℂ)
      [∀ x, IsFiniteMeasure (W x).variation] (D : ℝ)
      (hW : ∀ x, (W x).variation.real univ * (R : ℝ)^r ≤ D) :
      ‖∑ x : I, S x * B x (W x)‖ * (R : ℝ)^r ≤ C * (2*D) := by
    calc
      _ ≤ (∑ x : I, ‖S x * B x (W x)‖) * (R : ℝ)^r :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ∑ x : I, ‖S x‖ * (‖B x (W x)‖ * (R : ℝ)^r) := by
        rw [Finset.sum_mul]
        simp only [norm_mul, mul_assoc]
      _ ≤ ∑ x : I, ‖S x‖ * (2*D) := by
        apply Finset.sum_le_sum
        intro x _
        have hnorm := referenceDensityComplexTest_norm_le_variation (W x) (f x) (hf x)
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc
          _ ≤ (2 * (W x).variation.real univ) * (R : ℝ)^r :=
            mul_le_mul_of_nonneg_right hnorm (by positivity)
          _ ≤ _ := by rw [mul_assoc]; gcongr; exact hW x
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hbase' (n r : ℕ) : ‖c n r‖ * (R : ℝ)^r ≤ C*(2*A) :=
    hp r (fun x => V x n r) A (fun x => hbase (χ x) n r)
  have hdiff' (n n' r : ℕ) (hle : n ≤ n') : ‖c n' r - c n r‖ * (R : ℝ)^r ≤ C*(2*A)*θ^n := by
    let W (x : I) := V x n' r - V x n r
    letI (x : I) : IsFiniteMeasure (W x).variation :=
      isFiniteMeasure_of_le ((V x n' r).variation + (V x n r).variation) VectorMeasure.variation_sub_le
    have hB (x : I) : B x (V x n' r) - B x (V x n r) = B x (W x) := by
      dsimp only [B, W]
      rw [VectorMeasure.integral_sub_vectorMeasure (hRe x n' r) (hRe x n r),
        VectorMeasure.integral_sub_vectorMeasure (hIm x n' r) (hIm x n r)]
      ring
    unfold c
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hB]
    have hh := hp r W (A * θ^n) (fun x => hdiff (χ x) n n' r hle)
    simpa only [mul_assoc] using hh
  obtain ⟨b, hb, _, hAnalytic, hLocal⟩ :=
    referenceUV_sourcePairing_analyticCutoffLimit_of_pairwise c R hR (C*(2*A)) θ
      hθ₀ hθ₁ hbase' hdiff'
  have hK : Tendsto K atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop ((k : ℤ)-h).toNat] with n hn
    dsimp only [K]
    omega
  have hmatch : ∀ᶠ n in atTop, ∀ r,
      referenceDensityTorusPolarizedCoefficient L hL (K n) vHat J r = c n r := by
    filter_upwards [eventually_ge_atTop (-h).toNat] with n hn
    intro r
    have hu : h+(n : ℤ) = (K n : ℤ) := by dsimp only [K]; omega
    rw [referenceDensityTorusPolarizedCoefficient_eq_characterSum]
    apply Finset.sum_congr rfl
    intro x _
    have hx := referenceDensitySymmetricCharacterMatch (r := r) L hL (K n) h n hu
      (referenceDensityScaleCutoff_at_infraredEndpoint_eq_zero L hL) v hv heven (χ x) (p x) a
    rw [hx]
    dsimp only [V, S, B]
    ring
  have hb0 (r : ℕ) : b r = 0 := by
    have hz := (referenceDensityTorusPolarizedCoefficient_tendsto_zero L hL hL₁ hm
      J s hs r vHat hvHat).comp hK
    exact tendsto_nhds_unique (hb r) (hz.congr' (hmatch.mono fun n hn => hn r))
  let U := Metric.ball (0 : ℂ) (R : ℝ)
  let F := fun g : ℂ => ∑' r, b r * g^r
  have hzF : ∀ g ∈ U, F g = 0 := by
    have hRp : 0 < (R : ℝ) := hR
    refine referenceDensityAnalyticFunction_eq_zero_of_smallBall U Metric.isPreconnected_ball
      (Metric.mem_ball_self hRp) ((R : ℝ)/2) (by positivity)
      (Metric.ball_subset_ball (by linarith)) F hAnalytic ?_
    intro g _ _
    simp only [F, hb0, zero_mul, tsum_zero]
  apply (hLocal.congr_right hzF).congr_inseparable
  filter_upwards [hmatch] with n hn
  intro g _
  apply Inseparable.of_eq
  simp only [hn]

end TiltedIsing.Impl.RG
