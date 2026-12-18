-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredKineticRestoration
import all TiltedIsing.Impl.Reference.SelectedCenteredKineticMass
import all TiltedIsing.Impl.Reference.SelectedCenteredKineticPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredKineticBudget
import all TiltedIsing.Impl.Reference.ContinuumTorusWinding
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import Mathlib.Tactic

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem probe_weighted_difference_le {c T κ : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hκ : 0 ≤ κ) (m : ℝ × ℝ → ℂ)
    (hm : ContDiff ℝ ∞ m) (hs : ∀ q, c ≤ planeNorm q → m q = 0) :
    let cell := Metric.closedBall (0 : ℝ × ℝ) (T/2)
    let f := shellInverseFourierInterpolation m
    let W (y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ y 0)
    (∫⁻ y, W y * ‖cell.indicator (torusProbeKernel c T m) y - f y‖ₑ) ≤
      2 * ∫⁻ y in {y | T/2 ≤ ‖y‖}, W y * ‖f y‖ₑ := by
  classical
  intro cell f W
  let Out := {y : ℝ × ℝ | T/2 ≤ ‖y‖}
  let M (y : ℝ × ℝ) := W y * ‖f y‖ₑ
  have hOut : MeasurableSet Out := measurableSet_le measurable_const continuous_norm.measurable
  have hW : Measurable W := by
    unfold W referenceUV_steinerEdgeWeight
    simp only [dist_zero_right]
    fun_prop
  have hf : Continuous f :=
    (shellInverseFourierInterpolation_contDiff_of_smooth_compact _
      hm (hasCompactSupport_probeMultiplier c hs)).continuous
  have hM : Measurable M := hW.mul hf.measurable.enorm
  have hWmono {x y : ℝ × ℝ} (hxy : ‖x‖ ≤ ‖y‖) : W x ≤ W y := by
    apply ENNReal.ofReal_le_ofReal
    simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
    gcongr
  have hcell : MeasurableSet cell := Metric.isClosed_closedBall.measurableSet
  rw [← lintegral_add_compl _ hcell, two_mul]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ x in cell, ∑' n : ℤ × ℤ,
          Out.indicator M (x + referenceUV_imageDisplacement T n) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) hcell] with x hx
        have hx' : ‖x‖ ≤ T / 2 := by simpa only [cell, Metric.mem_closedBall, dist_zero_right] using hx
        let F (n : ℤ × ℤ) := imageSign n * f (x - referenceUV_imageDisplacement T n)
        have hzero : referenceUV_imageDisplacement T 0 = 0 := by
          apply Prod.ext <;> simp [referenceUV_imageDisplacement]
        have hF : F 0 = f x := by simp [F, imageSign, hzero]
        rw [indicator_of_mem hx, torusProbeKernel, irModeSum_eq_image hc m hm hs hT, ← hF]
        change W x * ‖(∑' n, F n) - F 0‖ₑ ≤ _
        refine (mul_le_mul' le_rfl (enorm_tsum_sub_at_zero_le (f := F))).trans ?_
        rw [← ENNReal.tsum_mul_left]
        conv_lhs => rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
        apply ENNReal.tsum_le_tsum
        intro n
        rw [Equiv.neg_apply]
        by_cases hn : n = 0
        · simp [hn]
        have he : x - referenceUV_imageDisplacement T (-n) =
            x + referenceUV_imageDisplacement T n := by
          apply Prod.ext <;> simp [referenceUV_imageDisplacement, mul_neg, sub_neg_eq_add]
        have hy := halfSide_le_norm_nonzero_image hT hx' hn
        rw [ite_eq_right (neg_ne_zero.mpr hn), indicator_of_mem (show _ ∈ Out from hy)]
        unfold F M
        rw [he, enorm_mul, ← ofReal_norm (imageSign _), norm_imageSign, ENNReal.ofReal_one, one_mul]
        exact mul_le_mul' (hWmono (hx'.trans hy)) le_rfl
      _ = ∫⁻ x, Out.indicator M x :=
        lintegral_square_images_eq T hT (Out.indicator M) (hM.indicator hOut)
      _ = _ := lintegral_indicator hOut M
  · have hsub : cellᶜ ⊆ Out := by
      intro y hy
      exact le_of_lt (lt_of_not_ge (by simpa only [cell, mem_compl_iff,
        Metric.mem_closedBall, dist_zero_right] using hy))
    calc
      _ = ∫⁻ y in cellᶜ, M y := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) hcell.compl] with y hy
        rw [indicator_of_notMem hy, zero_sub, enorm_neg]
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl

private theorem kineticDifference_weighted_le {T κ : ℝ} [Fact (0 < T)] (hκ : 0 ≤ κ)
    (P : GMT20Parameters) (s : ℝ) (z a : ℂ) (w : ℤˣ) :
    let m q := a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol P 2 0 z w q
    let ν := (volume.withDensityᵥ (shellInverseFourierInterpolation m)).map nativeCenteredKineticPositions
    let W (y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ y 0)
    (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(nativeCenteredC3KineticCoefficient P s T 0 z a w - ν).variation) ≤
      2 * ∫⁻ y in {y | T/2 ≤ ‖y‖}, W y * ‖shellInverseFourierInterpolation m y‖ₑ := by
  intro m ν W
  let f := shellInverseFourierInterpolation m
  let cell := Metric.closedBall (0 : ℝ × ℝ) (T/2)
  let u := cell.indicator (torusProbeKernel 4 T m)
  let μ : Measure (ℝ × ℝ) := volume
  have hcell : MeasurableSet cell := Metric.isClosed_closedBall.measurableSet
  have hm : ContDiff ℝ ∞ m := contDiff_const.mul (kineticSymbol_smooth P (by norm_num) 0 z w)
  have hsupport (y : ℝ × ℝ) (hy : 4 ≤ planeNorm y) : m y = 0 := by
    dsimp only [m]
    rw [kineticSymbol_support P (by norm_num) 0 z w y (by linarith only [hy]), mul_zero]
  have hfI : Integrable f μ := by
    obtain ⟨B, d, hB, hd, hdec⟩ := kineticSymbol_decay_chirality P w
    have hf : Continuous f :=
      (shellInverseFourierInterpolation_contDiff_of_smooth_compact _
        hm (hasCompactSupport_probeMultiplier 4 hsupport)).continuous
    let C := ‖a^2 * (s : ℂ)^3‖ * (B * ‖z‖ * P.sqrtDisc * 2^3)
    have hC : 0 ≤ C := by positivity [P.sqrtDisc_pos]
    apply ((referenceUV_planar_weight_integrable d hd).const_mul C).mono' hf.aestronglyMeasurable
    exact ae_of_all _ fun y => by
      have h := hdec P rfl (by norm_num : 0 < (2 : ℝ)) 0 z y
      simp only [pow_zero, div_one] at h
      dsimp only [f, m]
      rw [shellInverseFourierInterpolation_const_mul, norm_mul]
      refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
      rw [← mul_assoc]
      change C * Real.exp (-d * √(2 * ‖y‖)) ≤ C * ((1 + ‖y‖)^2 * Real.exp (-d * √‖y‖))
      have hd' : Real.exp (-d * √(2 * ‖y‖)) ≤ Real.exp (-d * √‖y‖) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left
          (Real.sqrt_le_sqrt (by linarith [norm_nonneg y])) (neg_nonpos.mpr hd.le)
      exact mul_le_mul_of_nonneg_left
        (hd'.trans (le_mul_of_one_le_left (Real.exp_nonneg _)
          (one_le_pow₀ (by linarith [norm_nonneg y])))) hC
  have huI : Integrable u μ :=
    (integrable_indicator_iff hcell).2 (kineticKernel_integrable 4 T m)
  have hμ : ((μ.restrict cell).withDensityᵥ (torusProbeKernel 4 T m)) = μ.withDensityᵥ u := by
    ext B hB
    rw [withDensityᵥ_apply (kineticKernel_integrable 4 T m) hB, withDensityᵥ_apply huI hB]
    change (∫ y in B, torusProbeKernel 4 T m y ∂μ.restrict cell) =
      ∫ y in B, cell.indicator (torusProbeKernel 4 T m) y ∂μ
    rw [setIntegral_indicator hcell, Measure.restrict_restrict hB, Set.inter_comm]
  have hdiff : nativeCenteredC3KineticCoefficient P s T 0 z a w - ν =
      (μ.withDensityᵥ (u-f)).map nativeCenteredKineticPositions := by
    unfold nativeCenteredC3KineticCoefficient pinnedKineticCoefficient
    change ((μ.restrict cell).withDensityᵥ (torusProbeKernel 4 T m)).map
      nativeCenteredKineticPositions - (μ.withDensityᵥ f).map nativeCenteredKineticPositions = _
    rw [hμ, withDensityᵥ_sub huI hfI]
    ext B hB
    simp only [sub_apply, VectorMeasure.map_apply _ kineticPositions_measurable hB]
  rw [hdiff]
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map (referenceUV_torusSteinerWeight_measurable T κ) kineticPositions_measurable,
    Measure.variation_withDensityᵥ (huI.sub hfI),
    lintegral_withDensity_eq_lintegral_mul₀ (huI.sub hfI).aestronglyMeasurable.enorm
      (g := fun y => referenceUV_torusSteinerWeight T κ (nativeCenteredKineticPositions y))
      (((referenceUV_torusSteinerWeight_measurable T κ).comp kineticPositions_measurable).aemeasurable)]
  change (∫⁻ y, ‖u y-f y‖ₑ * referenceUV_torusSteinerWeight T κ (nativeCenteredKineticPositions y)) ≤ _
  simp_rw [mul_comm (‖u _-f _‖ₑ)]
  refine (lintegral_mono fun y => mul_le_mul' ?_ le_rfl).trans
    (probe_weighted_difference_le (T := T) (by norm_num) Fact.out hκ m hm hsupport)
  let : Nonempty (Fin 2 ⊕ Fin 0) := ⟨.inl 0⟩
  refine (referencePlanar_torusSteinerWeight_le_planar T κ hκ _).trans_eq ?_
  have hpair (y : ℝ × ℝ) : Finset.univ.image (nativeCenteredKineticPositions y) = {(-y), 0} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      rcases i with i | i
      · fin_cases i <;> simp [nativeCenteredKineticPositions]
      · exact Fin.elim0 i
    · rintro (rfl | rfl)
      · exact ⟨.inl 1, rfl⟩
      · exact ⟨.inl 0, rfl⟩
  simp [referenceUV_steinerTupleWeight, hpair, referenceUV_steinerWeight, Metric.diam_pair,
    referenceUV_steinerEdgeWeight, referenceUV_steinerLength_pair]

/-- The signed kinetic contribution to the UV seed comparison decays at the
centered period, uniformly over charts with the same cutoff profile. -/
theorem nativeCenteredC3KineticCoefficient_signedWinding_le (Q : GMT20Parameters) :
    ∃ B d κ₀ : ℝ, 0 < B ∧ 0 < d ∧ 0 < κ₀ ∧
      ∀ (P : GMT20Parameters), P.chi = Q.chi →
      ∀ (s T κ : ℝ) [Fact (0 < T)], 0 < s → 0 ≤ κ → κ ≤ κ₀ →
      ∀ (z : ℂ) (w : ℤˣ),
        let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
        let m q := a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol P 2 0 z w q
        let ν := (volume.withDensityᵥ (shellInverseFourierInterpolation m)).map nativeCenteredKineticPositions
        (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(nativeCenteredC3KineticCoefficient P s T 0 z a w - ν).variation) ≤
          ENNReal.ofReal (B * ‖z‖ * Real.exp (-d * √(T/2))) := by
  obtain ⟨B₁, d₁, hB₁, hd₁, H₁⟩ := kineticSymbol_decay_chirality Q 1
  obtain ⟨B₂, d₂, hB₂, hd₂, H₂⟩ := kineticSymbol_decay_chirality Q (-1)
  let A := 8 * max B₁ B₂
  let d := min d₁ d₂ / 2
  have hA : 0 < A := mul_pos (by norm_num) (hB₁.trans_le (le_max_left _ _))
  have hd : 0 < d := half_pos (lt_min hd₁ hd₂)
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay hd
  refine ⟨2*A*I, d, d/4, by positivity, hd, by positivity, ?_⟩
  intro P hχ s T κ _ hs hκ hcap z w a m ν
  let W (y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ y 0)
  let envelope (y : ℝ × ℝ) := ENNReal.ofReal (A * ‖z‖ * Real.exp (-d * √‖y‖))
  let tail := Real.exp (-d * √(T/2))
  have hdec (y : ℝ × ℝ) :
      ‖shellInverseFourierInterpolation m y‖ ≤ A * ‖z‖ * Real.exp (-(2*d) * √‖y‖) := by
    have compare (B e : ℝ) (hB : 0 ≤ B) (hB' : B ≤ max B₁ B₂) (he : min d₁ d₂ ≤ e)
        (H : ‖shellInverseFourierInterpolation (nativeCenteredKineticSymbol P 2 0 z w) y‖ ≤
          B * ‖z‖ * P.sqrtDisc * 2^3 * Real.exp (-e * √(2 * ‖y‖))) :
        ‖shellInverseFourierInterpolation m y‖ ≤ A * ‖z‖ * Real.exp (-(2*d) * √‖y‖) := by
      dsimp only [m]
      rw [show a^2 * (s : ℂ)^3 = (P.sqrtDisc : ℂ)⁻¹ from fieldAreaNormalization P hs,
        shellInverseFourierInterpolation_const_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos P.sqrtDisc_pos]
      refine (mul_le_mul_of_nonneg_left H (by positivity [P.sqrtDisc_pos])).trans ?_
      rw [show P.sqrtDisc⁻¹ * (B * ‖z‖ * P.sqrtDisc * 2^3 * Real.exp (-e * √(2 * ‖y‖))) =
        8 * B * ‖z‖ * Real.exp (-e * √(2 * ‖y‖)) by field_simp [P.sqrtDisc_pos.ne']; ring]
      dsimp only [A]
      have he' : 0 ≤ e := (lt_min hd₁ hd₂).le.trans he
      have hroot : √‖y‖ ≤ √(2 * ‖y‖) := Real.sqrt_le_sqrt (by linarith [norm_nonneg y])
      have hexp : Real.exp (-e * √(2 * ‖y‖)) ≤ Real.exp (-(2*d) * √‖y‖) := by
        apply Real.exp_le_exp.mpr
        have heq : 2*d = min d₁ d₂ := by dsimp [d]; ring
        rw [heq]
        nlinarith only [mul_le_mul_of_nonneg_left hroot he',
          mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg ‖y‖)]
      gcongr
    rcases Int.units_eq_one_or w with h | h
    · subst w
      exact compare B₁ d₁ hB₁.le (le_max_left _ _) (min_le_left _ _)
        (by simpa using H₁ P hχ (by norm_num : 0 < (2 : ℝ)) 0 z y)
    · subst w
      exact compare B₂ d₂ hB₂.le (le_max_right _ _) (min_le_right _ _)
        (by simpa using H₂ P hχ (by norm_num : 0 < (2 : ℝ)) 0 z y)
  have hmass' : (∫⁻ y, W y * envelope y) ≤ ENNReal.ofReal (A * ‖z‖ * I) := by
    simpa only [one_smul, one_mul, one_pow, div_one] using
      hmass (s := 1) (A := A * ‖z‖) (κ := κ) (t := 1) zero_lt_one
        (by positivity) hκ hcap zero_le_one le_rfl envelope (by simp [envelope])
  refine (kineticDifference_weighted_le hκ P s z a w).trans ?_
  calc
    _ ≤ 2 * ∫⁻ y in {y | T/2 ≤ ‖y‖}, W y * envelope y * ENNReal.ofReal tail := by
      refine mul_le_mul' le_rfl ?_
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ)))
        (measurableSet_le measurable_const continuous_norm.measurable :
          MeasurableSet {y : ℝ × ℝ | T/2 ≤ ‖y‖})] with y hy
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      refine (hdec y).trans ?_
      rw [show -(2*d) * √‖y‖ = -d * √‖y‖ + -d * √‖y‖ by ring, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hy) (by linarith)))
        (by positivity)
    _ ≤ 2 * ∫⁻ y, W y * envelope y * ENNReal.ofReal tail :=
      mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)
    _ = 2 * ((∫⁻ y, W y * envelope y) * ENNReal.ofReal tail) := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * A * I * ‖z‖ * tail) := by
      refine (mul_le_mul' le_rfl (mul_le_mul' hmass' le_rfl)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

end TiltedIsing.Impl.Reference.Packet7R1
