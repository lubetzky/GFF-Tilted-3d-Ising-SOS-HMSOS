-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
public import TiltedIsing.Impl.RG.AllOrderReferenceAdaptedSupport
public import TiltedIsing.Impl.Reference.C3WardSpatialSource
import TiltedIsing.Impl.Reference.ContinuumTorusLine
import TiltedIsing.Impl.RG.ReferenceLatticeUVSchwartzPoisson
import TiltedIsing.Impl.Height.HeightTestSummable
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal SchwartzMap FourierTransform BigOperators

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Periodization of the profile of amplitude (k^{-1}) and spatial width (k). -/
@[expose] noncomputable def packet9UVPeriodizedScaledProfile (L : ℝ) [Fact (0 < L)] (k : ℝ)
    (f : 𝓢(ℝ × ℝ, ℂ)) (p : ReferenceUVSquareTorus L) : ℂ :=
  ∑' z : ℤ × ℤ, (k⁻¹ : ℂ) * f (k⁻¹ •
    (referenceUV_squareCellLift L p + referenceUV_imageDisplacement L z))

/-- A periodized continuum test has a uniform integrated and supremum budget
when the period is at least the source width. -/
theorem packet9UVPeriodizedScaledProfile_testingBudget :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ} [Fact (0 < L)] {k : ℝ}, 0 < k → k ≤ L →
      ∀ (f : 𝓢(ℝ × ℝ, ℂ)) {A : ℝ}, 0 ≤ A →
        (SchwartzMap.seminorm ℝ 0 0 f ≤ A) → (SchwartzMap.seminorm ℝ 4 0 f ≤ A) →
        (∫ x, ‖f x‖) ≤ A →
      Measurable (packet9UVPeriodizedScaledProfile L k f) ∧
      (∫⁻ x, ‖packet9UVPeriodizedScaledProfile L k f x‖ₑ ∂volume) ≤ ENNReal.ofReal (A * k) ∧
      ∀ x, ‖packet9UVPeriodizedScaledProfile L k f x‖ ≤ C * A / k := by
  let w (z : ℤ) : ℝ := ((1 + |(z : ℝ)|)^2)⁻¹
  let W (z : ℤ × ℤ) := w z.1 * w z.2
  have hW₀ (z : ℤ × ℤ) : 0 ≤ W z := by dsimp [W, w]; positivity
  have hsum : Summable W := summable_inv_one_add_abs_sq.mul_of_nonneg
    summable_inv_one_add_abs_sq (fun _ => by positivity) (fun _ => by positivity)
  refine ⟨256 * ∑' z, W z, by positivity, ?_⟩
  intro L hL k hk hkL f A hA h₀ h₄ h₁
  let D (x : ℝ × ℝ) : ℂ := (k⁻¹ : ℂ) * f (k⁻¹ • x)
  have hD : Continuous D := by
    have hh : Continuous (fun x : ℝ × ℝ => k⁻¹ • x) := by fun_prop
    exact (f.continuous.comp hh).const_mul _
  let row (p : ReferenceUVSquareTorus L) (z : ℤ × ℤ) :=
    D (referenceUV_squareCellLift L p + referenceUV_imageDisplacement L z)
  have hm (z : ℤ × ℤ) : Measurable (fun p => row p z) :=
    hD.measurable.comp ((referenceUV_squareCellLift_measurable L).add measurable_const)
  change Measurable (fun p => ∑' z, row p z) ∧ _ ∧ _
  refine ⟨Measurable.tsum hm, ?_, ?_⟩
  · change (∫⁻ p, ‖∑' z, row p z‖ₑ ∂volume) ≤ _
    have hImages : Measurable (fun x : ℝ × ℝ =>
        ∑' z : ℤ × ℤ, ‖D (x + referenceUV_imageDisplacement L z)‖ₑ) :=
      Measurable.tsum fun z => (hD.measurable.comp (measurable_id.add measurable_const)).enorm
    calc
      _ ≤ ∫⁻ p, ∑' z, ‖row p z‖ₑ ∂volume :=
        lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
      _ = ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
          ∑' z : ℤ × ℤ, ‖D (x + referenceUV_imageDisplacement L z)‖ₑ :=
        (referenceUV_squareCellLift_preserving L).lintegral_comp hImages
      _ = ∫⁻ x : ℝ × ℝ, ‖D x‖ₑ := by
        exact lintegral_square_images_eq L hL.out (fun x => ‖D x‖ₑ) hD.measurable.enorm
      _ ≤ _ := by
        have hDnorm (x : ℝ × ℝ) : ‖D x‖ = k⁻¹ * ‖f (k⁻¹ • x)‖ := by
          dsimp only [D]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
        have hi : Integrable (fun x : ℝ × ℝ => ‖D x‖) := by
          simpa only [hDnorm] using ((f.integrable.norm.comp_smul (inv_ne_zero hk.ne')).const_mul k⁻¹)
        simp_rw [← ofReal_norm]
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        simp_rw [hDnorm]
        have hScale := Measure.integral_comp_smul_of_nonneg (volume : Measure (ℝ × ℝ))
          (fun x => ‖f x‖) (k⁻¹) (hR := inv_nonneg.mpr hk.le)
        rw [integral_const_mul, hScale, Module.finrank_prod, Module.finrank_self]
        simp only [Nat.reduceAdd, smul_eq_mul, inv_pow, inv_inv]
        rw [show k⁻¹ * (k^2 * ∫ x, ‖f x‖) = k * ∫ x, ‖f x‖ by
          field_simp]
        exact (mul_le_mul_of_nonneg_left h₁ hk.le).trans_eq (mul_comm _ _)
  · intro p
    let x := referenceUV_squareCellLift L p
    have hx (a : AddCircle L) : |referenceUV_circleCellLift L a| ≤ L / 2 := by
      have hp := (AddCircle.measurableEquivIoc L (-L/2) a).property
      change -L/2 < referenceUV_circleCellLift L a ∧ referenceUV_circleCellLift L a ≤ -L/2 + L at hp
      exact abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hpt (z : ℤ × ℤ) : ‖row p z‖ ≤ (256 * A / k) * W z := by
      let y := k⁻¹ • (x + referenceUV_imageDisplacement L z)
      have hcoord (j : ℤ) (v : ℝ) (hv : |v| ≤ L / 2) :
          1 + |(j : ℝ)| ≤ 2 * (1 + |k⁻¹ * (v + L * j)|) := by
        have ht := abs_add_le (v + L * (j : ℝ)) (-v)
        rw [add_neg_cancel_comm, abs_mul, abs_of_pos hL.out, abs_neg] at ht
        have hs : |v + L * (j : ℝ)| / L ≤ |v + L * (j : ℝ)| / k := by
          gcongr
        have hh : |(j : ℝ)| ≤ |v + L * (j : ℝ)| / L + 1 / 2 := by
          have hdiv := (le_div_iff₀ hL.out).2 (by linarith : |(j : ℝ)| * L ≤
            |v + L * (j : ℝ)| + L / 2)
          rw [add_div, show L / 2 / L = 1 / 2 by field_simp [hL.out.ne']] at hdiv
          exact hdiv
        rw [abs_mul, abs_of_pos (inv_pos.mpr hk), inv_mul_eq_div]
        linarith [abs_nonneg (v + L * (j : ℝ)), div_nonneg (abs_nonneg (v + L * (j : ℝ))) hk.le]
      have hfirst : 1 + |(z.1 : ℝ)| ≤ 2 * (1 + ‖y‖) := by
        refine (hcoord z.1 x.1 (hx p.1)).trans ?_
        have h : |k⁻¹ * (x.1 + L * (z.1 : ℝ))| ≤ ‖y‖ := by
          simpa only [y, Prod.smul_fst, Prod.fst_add, smul_eq_mul, Real.norm_eq_abs,
            referenceUV_imageDisplacement] using norm_fst_le y
        exact mul_le_mul_of_nonneg_left (add_le_add_right h 1) (by norm_num)
      have hsecond : 1 + |(z.2 : ℝ)| ≤ 2 * (1 + ‖y‖) := by
        refine (hcoord z.2 x.2 (hx p.2)).trans ?_
        have h : |k⁻¹ * (x.2 + L * (z.2 : ℝ))| ≤ ‖y‖ := by
          simpa only [y, Prod.smul_snd, Prod.snd_add, smul_eq_mul, Real.norm_eq_abs,
            referenceUV_imageDisplacement] using norm_snd_le y
        exact mul_le_mul_of_nonneg_left (add_le_add_right h 1) (by norm_num)
      have hn : (1 + ‖y‖)^4 * ‖f y‖ ≤ 16 * A := by
        by_cases hy : ‖y‖ ≤ 1
        · have hh : (1 + ‖y‖)^4 ≤ (2 : ℝ)^4 := by gcongr; linarith
          exact (mul_le_mul hh ((SchwartzMap.norm_le_seminorm ℝ f y).trans h₀)
            (norm_nonneg _) (by positivity)).trans_eq (by norm_num)
        · have hh : (1 + ‖y‖)^4 ≤ (2 * ‖y‖)^4 := by gcongr; linarith
          have hfy := (SchwartzMap.norm_pow_mul_le_seminorm ℝ f 4 y).trans h₄
          refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
          rw [mul_pow, mul_assoc]
          exact (mul_le_mul_of_nonneg_left hfy (by positivity)).trans_eq (by norm_num)
      have hpiece :
          ‖f y‖ * ((1 + |(z.1 : ℝ)|)^2 * (1 + |(z.2 : ℝ)|)^2) ≤ 256 * A := by
        calc
          _ ≤ ((2 * (1 + ‖y‖))^2 * (2 * (1 + ‖y‖))^2) * ‖f y‖ := by
            rw [mul_comm ‖f y‖]
            gcongr
          _ = 16 * ((1 + ‖y‖)^4 * ‖f y‖) := by ring
          _ ≤ _ := by linarith
      have hy' : ‖f y‖ ≤ 256 * A * W z := by
        unfold W w
        rw [← mul_inv, ← div_eq_mul_inv]
        exact (le_div_iff₀ (by positivity)).mpr hpiece
      change ‖(k⁻¹ : ℂ) * f y‖ ≤ _
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
      exact (mul_le_mul_of_nonneg_left hy' (by positivity)).trans_eq (by ring)
    have hs := (hsum.mul_left (256 * A / k)).of_nonneg_of_le (fun z => norm_nonneg _) hpt
    calc
      ‖packet9UVPeriodizedScaledProfile L k f p‖ ≤ ∑' z, ‖row p z‖ :=
        norm_tsum_le_tsum_norm hs
      _ ≤ (256 * A / k) * ∑' z, W z := by
        rw [← tsum_mul_left]
        exact hs.tsum_le_tsum hpt (hsum.mul_left _)
      _ = _ := by ring

/-- The normalized reciprocal coefficients of the spatial profile agree with
the periodized test in the Ward readout. -/
theorem packet9UVPeriodizedScaledProfile_eq_WardSpatialProfile
    {L k : ℝ} [Fact (0 < L)] (hk : 0 < k) (f : 𝓢(ℝ × ℝ, ℂ))
    (S : Finset (ℤ × ℤ)) :
    let E : ReferenceSamplingPlane ≃L[ℝ] ℝ × ℝ := referencePairCoordinates.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (k⁻¹ * L)
        (mul_ne_zero (inv_ne_zero hk.ne') (Fact.out : 0 < L).ne')))
    let F := (k⁻¹ : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E f
    let a (z : ℤ × ℤ) := 𝓕 F (referenceLatticePoint ((finTwoArrowEquiv ℤ).symm z))
    (∀ z ∉ S, a z = 0) →
    packet9UVPeriodizedScaledProfile L k f = packet7C3WardSpatialProfile L S a := by
  classical
  intro E F a ha
  funext p
  let x := referenceUV_squareCellLift L p
  have hL := (Fact.out : 0 < L)
  let b : Fin 2 → ℝ := ![x.1 / L, x.2 / L]
  have hF := referenceLattice_shifted_poisson_of_continuous F
    (referenceLattice_periodized_continuous_schwartz F) b
  have hterms (z : ℤ × ℤ) :
      F (WithLp.toLp 2 (b + ![(z.1 : ℝ), (z.2 : ℝ)])) =
        (k⁻¹ : ℂ) * f (k⁻¹ • (x + referenceUV_imageDisplacement L z)) := by
    simp only [F, smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, smul_eq_mul]
    congr 2
    change (k⁻¹ * L) • referencePairCoordinates
      (WithLp.toLp 2 (b + ![(z.1 : ℝ), (z.2 : ℝ)])) = _
    ext <;> simp [b, referencePairCoordinates, referenceUV_imageDisplacement] <;>
      field_simp [hL.ne'] <;> ring
  simp_rw [hterms] at hF
  change (∑' z : ℤ × ℤ, (k⁻¹ : ℂ) * f (k⁻¹ • (x + referenceUV_imageDisplacement L z))) = _
  rw [hF, ← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  have hphase (z : ℤ × ℤ) :
      UnitAddTorus.mFourier ((finTwoArrowEquiv ℤ).symm z)
        (fun i => ((b i : ℝ) : UnitAddCircle)) = referenceUV_densityPhase L (-z) p := by
    rw [← referenceUV_squareCellLift_quotient L p]
    change _ = referenceUV_densityPhase L (-z) (referenceUV_toSquareTorus L x)
    simp [UnitAddTorus.mFourier, Fin.prod_univ_two, finTwoArrowEquiv, b,
      referenceUV_densityPhase, referenceUV_toSquareTorus, div_eq_inv_mul]
    congr 2 <;> ring
  simp_rw [hphase]
  unfold packet7C3WardSpatialProfile
  apply tsum_eq_sum
  intro z hz
  change a z * _ = 0
  rw [ha z hz, zero_mul]

end TiltedIsing.Impl.RG.Weak51
