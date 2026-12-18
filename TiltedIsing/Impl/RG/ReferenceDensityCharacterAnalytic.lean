-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensitySymmetricCharacterMatch
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareCouplingAnalytic
import TiltedIsing.Impl.RG.ReferenceDensityFullBubbleBound
import TiltedIsing.Impl.RG.ReferenceDensityPolarizedTransferLimit
import TiltedIsing.Impl.RG.ReferenceDensityAnalyticExtension
import Mathlib.Tactic

/-! # Analytic ultraviolet limit of the actual restored Fourier pairings -/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace TiltedIsing.Impl.RG

private theorem real_test_norm_le_variation {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (ψ : X → ℝ) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ‖∫ᵛ z, ψ z ∂•μ‖ ≤ μ.variation.real univ := by
  have h := VectorMeasure.norm_integral_le_of_norm_le_const
    (B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)) (μ := μ) (f := ψ)
    (Filter.Eventually.of_forall hψ)
  rw [one_mul] at h
  exact h.trans (mul_le_of_le_one_left ENNReal.toReal_nonneg ContinuousLinearMap.opNorm_lsmul_le)

/-- The complex pairing from two real components is bounded by total variation. -/
theorem referenceDensityComplexTest_norm_le_variation {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∫ᵛ x, (f x).re ∂•μ) + Complex.I * ∫ᵛ x, (f x).im ∂•μ‖ ≤
      2 * μ.variation.real univ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, two_mul]
  exact add_le_add (real_test_norm_le_variation μ _ fun x => (Complex.abs_re_le_norm _).trans (hf x))
    (real_test_norm_le_variation μ _ fun x => (Complex.abs_im_le_norm _).trans (hf x))

/-- At fixed volume, a restored product of source Fourier characters
with a nonzero source transfer has a zero UV limit on the full coupling
disc under the two named variation estimates. -/
theorem referenceDensityHigherCharacter_tendsto_zero_of_pairwiseVariation
    {m : ℕ} (hm : 3 ≤ m) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (heven : ∀ z, v (-z) = v z)
    (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) (a s : Fin m) (hs : p s ≠ 0)
    (R : ℝ≥0) (hR : 0 < R) (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    let h := referenceDensityTorusIRScaleIndex L - 1
    let K := fun n : ℕ => (h + (n : ℤ)).toNat
    let μ := fun n r => referenceUV_torusCoefficient (r := r) L hL v χ
      (Fin.elim0 : Fin 0 → Bool × Bool) (K n) h n (Sum.inr a)
    let vHat := fun q => ∫ z, v z * referenceDensityTorusCharacter L q z
    let J : Fin m → ReferenceDensityTorusSource := fun j => {⟨χ j, p j, 1⟩}
    Summable (fun p => ‖vHat p‖) →
    (∀ n r, (μ n r).variation.real univ * (R : ℝ)^r ≤ A) →
    (∀ n n' r, n ≤ n' → (μ n' r - μ n r).variation.real univ * (R : ℝ)^r ≤ A * θ^n) →
    TendstoLocallyUniformlyOn
      (fun n (g : ℂ) => ∑' r, referenceDensityTorusPolarizedCoefficient L hL (K n) vHat J r * g^r)
      0 atTop (Metric.ball (0 : ℂ) R) := by
  classical
  intro h K μ vHat J hvHat hbase hdiff
  letI : Nonempty (Fin m) := ⟨a⟩
  letI (r : ℕ) : Nonempty (Fin (r+m)) := ⟨a.natAdd r⟩
  let f := referenceDensityLiftedSourceCharacter L p
  let c (n r : ℕ) := (∫ᵛ z, (f z).re ∂•(μ n r)) + Complex.I * ∫ᵛ z, (f z).im ∂•(μ n r)
  let S := (if ∑ j, p j = 0 then (L : ℂ)^2 else 0) *
      (((L : ℂ)^2)^m)⁻¹ * (m.factorial : ℂ) * (-1 : ℂ)^m
  let U := Metric.ball (0 : ℂ) (R : ℝ)
  let (n r : ℕ) : IsFiniteMeasure (μ n r).variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v χ Fin.elim0 (K n) h n (Sum.inr a)
  have hf (z) : ‖f z‖ ≤ 1 := (referenceDensityLiftedSourceCharacter_norm L p z).le
  have hRe (n r : ℕ) : (μ n r).Integrable (fun z => (f z).re) :=
    (integrable_const (1 : ℝ)).mono'
      (referenceDensityLiftedSourceCharacter_re_measurable L p).aestronglyMeasurable
      (Eventually.of_forall fun z => (Complex.abs_re_le_norm _).trans (hf z))
  have hIm (n r : ℕ) : (μ n r).Integrable (fun z => (f z).im) :=
    (integrable_const (1 : ℝ)).mono'
      (referenceDensityLiftedSourceCharacter_im_measurable L p).aestronglyMeasurable
      (Eventually.of_forall fun z => (Complex.abs_im_le_norm _).trans (hf z))
  have hbase' (n r : ℕ) : ‖c n r‖ * (R : ℝ)^r ≤ 2*A := by
    calc
      _ ≤ (2 * (μ n r).variation.real univ) * (R : ℝ)^r :=
        mul_le_mul_of_nonneg_right (referenceDensityComplexTest_norm_le_variation _ f hf) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact hbase n r
  have hdiff' (n n' r : ℕ) (hle : n ≤ n') : ‖c n' r - c n r‖ * (R : ℝ)^r ≤ (2*A)*θ^n := by
    have : IsFiniteMeasure (μ n' r - μ n r).variation :=
      isFiniteMeasure_of_le ((μ n' r).variation + (μ n r).variation) VectorMeasure.variation_sub_le
    have hd : c n' r - c n r =
        (∫ᵛ z, (f z).re ∂•(μ n' r - μ n r)) + Complex.I *
          ∫ᵛ z, (f z).im ∂•(μ n' r - μ n r) := by
      unfold c
      rw [VectorMeasure.integral_sub_vectorMeasure (hRe n' r) (hRe n r),
        VectorMeasure.integral_sub_vectorMeasure (hIm n' r) (hIm n r)]
      ring
    rw [hd]
    calc
      _ ≤ (2 * (μ n' r - μ n r).variation.real univ) * (R : ℝ)^r :=
        mul_le_mul_of_nonneg_right (referenceDensityComplexTest_norm_le_variation _ f hf) (by positivity)
      _ ≤ 2*(A * θ^n) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hdiff n n' r hle) (by norm_num)
      _ = _ := by ring
  obtain ⟨b, hb, _, hAnalytic, hLocal⟩ :=
    referenceUV_sourcePairing_analyticCutoffLimit_of_pairwise c R hR (2*A) θ hθ₀ hθ₁ hbase' hdiff'
  have hK : Tendsto K atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop ((k : ℤ)-h).toNat] with n hn
    dsimp only [K]
    omega
  have hmatch : ∀ᶠ n in atTop, ∀ r,
      referenceDensityTorusPolarizedCoefficient L hL (K n) vHat J r = S * c n r := by
    filter_upwards [eventually_ge_atTop (-h).toNat] with n hn
    intro r
    have hu : h+(n : ℤ) = (K n : ℤ) := by dsimp only [K]; omega
    exact referenceDensitySymmetricCharacterMatch L hL (K n) h n hu
      (referenceDensityScaleCutoff_at_infraredEndpoint_eq_zero L hL) v hv heven χ p a
  have hb0 (r : ℕ) : S * b r = 0 := by
    have hs' : ∀ j ∈ J s, j.momentum ≠ 0 := by
      intro j hj
      have hj' := Finset.mem_singleton.mp hj
      simpa only [hj'] using hs
    have hz := (referenceDensityTorusPolarizedCoefficient_tendsto_zero L hL hL₁ hm
      J s hs' r vHat hvHat).comp hK
    exact tendsto_nhds_unique ((hb r).const_mul S)
      (hz.congr' (hmatch.mono fun n hn => hn r))
  let F := fun g : ℂ => S * ∑' r, b r * g^r
  have hF : AnalyticOnNhd ℂ F U := hAnalytic.const_smul (c := S)
  have hzF : ∀ g ∈ U, F g = 0 := by
    have hRp : 0 < (R : ℝ) := hR
    refine referenceDensityAnalyticFunction_eq_zero_of_smallBall U Metric.isPreconnected_ball
      (Metric.mem_ball_self hRp) ((R : ℝ)/2) (by positivity)
      (Metric.ball_subset_ball (by linarith)) F hF ?_
    intro g _ _
    simp only [F, ← tsum_mul_left, ← mul_assoc, hb0, zero_mul, tsum_zero]
  have hconst : TendstoLocallyUniformlyOn (fun (_ : ℕ) (_ : ℂ) => S)
      (fun _ => S) atTop U :=
    (tendsto_const_nhds.tendstoUniformlyOn_const U).tendstoLocallyUniformlyOn
  have hLocal' : TendstoLocallyUniformlyOn (fun n (g : ℂ) => S * ∑' r, c n r * g^r) F atTop U :=
    hconst.mul₀ hLocal continuousOn_const hAnalytic.continuousOn
  apply (hLocal'.congr_right hzF).congr_inseparable
  filter_upwards [hmatch] with n hn
  intro g _
  apply Inseparable.of_eq
  simp only [hn, mul_assoc, tsum_mul_left]

end TiltedIsing.Impl.RG
