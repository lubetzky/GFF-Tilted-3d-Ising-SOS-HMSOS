-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedUpper
import TiltedIsing.Impl.Transfer.DeletedDeterminantNearZero
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # The integral cost of smoothing the two logarithmic zeros -/

public section

namespace TiltedIsing.Impl.Transfer

open Filter RG Set MeasureTheory
open scoped ENNReal Pointwise

local notation "X" => (ℝ × ℝ)
local notation "I" => (Icc (-Real.pi) Real.pi)

private noncomputable def quarticSmoothingProfile (x : X) : ℝ :=
  Real.log (1+(‖x‖⁻¹)^4)/4

private theorem quarticSmoothingProfile_nonneg (x : X) : 0 ≤ quarticSmoothingProfile x :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)

private theorem quarticSmoothingProfile_measurable : Measurable quarticSmoothingProfile := by
  unfold quarticSmoothingProfile
  fun_prop

private theorem quarticSmoothingProfile_integrable : Integrable quarticSmoothingProfile := by
  let S : Set X := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let f (x : X) := Real.log 2 / 4 + |Real.log ‖x‖|
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hScompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hf : IntegrableOn f S :=
    (integrableOn_const hScompact.measure_lt_top.ne).add (rgIntegrableOn_log_norm_square 1 one_pos).abs
  let g (x : ℝ) := (1 + x^2)⁻¹
  let G (x : X) := g x.1 * g x.2
  have hG : Integrable G := by
    rw [Measure.volume_eq_prod]
    exact integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  refine ((hf.integrable_indicator hS).add hG).mono' quarticSmoothingProfile_measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (quarticSmoothingProfile_nonneg _)]
  change quarticSmoothingProfile x ≤ S.indicator f x + G x
  have hGnonneg : 0 ≤ G x := by dsimp [G,g]; positivity
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    apply le_trans ?_ (le_add_of_nonneg_right hGnonneg)
    rcases eq_or_ne x 0 with rfl | hx₀
    · simp only [quarticSmoothingProfile, f, norm_zero, inv_zero, zero_pow (by decide : (4 : ℕ) ≠ 0),
        add_zero, Real.log_one, zero_div, Real.log_zero, abs_zero]
      exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    let r := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx₀
    have hr₁ : r ≤ 1 := by
      rw [show r = ‖x‖ from rfl, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨abs_le.mpr hx.1, abs_le.mpr hx.2⟩
    have hpow : 1 ≤ (r⁻¹)^4 := one_le_pow₀ ((one_le_inv₀ hr).mpr hr₁)
    have hl := Real.log_le_log (show 0 < 1+(r⁻¹)^4 by positivity)
      (show 1 + (r⁻¹)^4 ≤ 2*(r⁻¹)^4 by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_inv] at hl
    change Real.log (1+(r⁻¹)^4)/4 ≤ Real.log 2 / 4 + |Real.log r|
    linarith [neg_abs_le (Real.log r)]
  · rw [Set.indicator_of_notMem hx, zero_add]
    let r := ‖x‖
    have hr : 1 ≤ r := by
      by_contra! hn
      apply hx
      have h₁ := (norm_fst_le x).trans hn.le
      have h₂ := (norm_snd_le x).trans hn.le
      rw [Real.norm_eq_abs] at h₁ h₂
      exact ⟨abs_le.mp h₁, abs_le.mp h₂⟩
    have h₁ : x.1^2 ≤ r^2 := by
      rw [← sq_abs x.1, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) _
    have h₂ : x.2^2 ≤ r^2 := by
      rw [← sq_abs x.2, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) _
    have hr₂ : 1 ≤ r^2 := one_le_pow₀ hr
    have hproduct : (1+x.1^2)*(1+x.2^2) ≤ 4*r^4 := by
      calc
        _ ≤ (2*r^2)*(2*r^2) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = _ := by ring
    unfold quarticSmoothingProfile
    change Real.log (1 + (r⁻¹)^4)/4 ≤ (1+x.1^2)⁻¹ * (1+x.2^2)⁻¹
    refine (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (by positivity)) (by norm_num)).trans ?_
    rw [add_sub_cancel_left, ← mul_inv, inv_pow]
    rw [show (r^4)⁻¹ / 4 = (4*r^4)⁻¹ by ring]
    exact inv_anti₀ (by positivity) hproduct

private theorem rgFourierProjection_centered_measurePreserving (z : X) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    MeasurePreserving (fun x => rgFourierProjection (z+x)) (volume.restrict (I ×ˢ I)) volume := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  have hμ : (volume : Measure ℝ).restrict (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) =
      volume.restrict I := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hq := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  rw [hμ] at hq
  have h := hq.prod hq
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h
  have htrans : MeasurePreserving (fun x : FourierTorus => x + rgFourierProjection z) volume volume := by
    rw [Measure.volume_eq_prod]
    exact measurePreserving_add_right (volume.prod volume) _
  convert htrans.comp h using 1
  funext x
  apply Prod.ext <;> simp [rgFourierProjection, add_comm]

private theorem rgQuarticSmoothingProfile_torusIntegral (p : FourierTorus) {s : ℝ} (hs : 0 < s) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    let g := fun k : FourierTorus => Real.log (1+(s / dist k p)^4)/4
    Integrable g ∧ (∫ k, g k) ≤ s^2 * ∫ x : X, quarticSmoothingProfile x := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  intro g
  obtain ⟨z,hz⟩ := rgFourierProjection_surjective p
  have hmp := rgFourierProjection_centered_measurePreserving z
  have hg : Measurable g := by
    dsimp [g]
    fun_prop
  let T : Set X := I ×ˢ I
  have hT : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have heq' (x : X) (hx : x ∈ T) :
      (g ∘ fun x => rgFourierProjection (z+x)) x = quarticSmoothingProfile (s⁻¹ • x) := by
    have hnorm : ‖x‖ ≤ Real.pi := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨abs_le.mpr hx.1, abs_le.mpr hx.2⟩
    change Real.log (1+(s / dist (rgFourierProjection (z+x)) p)^4)/4 = _
    rw [← hz, rgFourierProjection_dist_eq_norm_of_le_pi z x hnorm]
    unfold quarticSmoothingProfile
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_inv, inv_inv]
    simp only [div_eq_mul_inv]
  have hcomp : Integrable (fun x : X => quarticSmoothingProfile (s⁻¹ • x)) volume :=
    quarticSmoothingProfile_integrable.comp_smul (inv_ne_zero hs.ne')
  refine ⟨(hmp.integrable_comp hg.aestronglyMeasurable).mp
    (hcomp.integrableOn.congr_fun (fun x hx => (heq' x hx).symm) hT), ?_⟩
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]
  change (∫ x in T, (g ∘ fun x => rgFourierProjection (z+x)) x) ≤ _
  rw [setIntegral_congr_fun hT heq', Measure.setIntegral_comp_smul_of_pos volume
    quarticSmoothingProfile T (inv_pos.mpr hs)]
  simp only [Module.finrank_prod, Module.finrank_self, smul_eq_mul, inv_pow, inv_inv]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral quarticSmoothingProfile_integrable
      (Eventually.of_forall quarticSmoothingProfile_nonneg)) (sq_nonneg s)

private theorem rgQuarticLogRegularization_sub_logNorm_eq (ε : ℝ) {u : ℂ} (hu : u ≠ 0) :
    rgQuarticLogRegularization ε u - Real.log ‖u‖ =
      Real.log (1+(ε/‖u‖)^4)/4 := by
  let t := ‖u‖
  have ht : 0 < t := norm_pos_iff.mpr hu
  have hfac : (Complex.normSq u)^2 + ε^4 = t^4 * (1+(ε/t)^4) := by
    rw [Complex.normSq_eq_norm_sq]
    change (t^2)^2 + ε^4 = _
    field_simp [ht.ne']
  unfold rgQuarticLogRegularization
  rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  change (4*Real.log t + Real.log (1+(ε/t)^4))/4 - Real.log t = _
  ring

/-- The integral cost of regularizing the actual dressed logarithm is quadratic
in the smoothing radius. The two zeros have identical integrable rescaled
majorants, so the constant is independent of the grid and character. -/
theorem rgDressedQuarticLog_integral_sub_logNorm
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    let D := rgDressedFourierDispersion (F.physicalSetup y)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      Integrable (fun k => Real.log ‖D k‖) ∧
      0 ≤ (∫ k, rgQuarticLogRegularization ε (D k)) - (∫ k, Real.log ‖D k‖) ∧
      (∫ k, rgQuarticLogRegularization ε (D k)) - (∫ k, Real.log ‖D k‖) ≤ C*ε^2 := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  intro D
  let p₁ := rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup y))
  let p₂ := rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup y))
  obtain ⟨c,hc,hlo⟩ := rgDressedFourierDispersion_globalLower F y
  let A := ∫ x : X, quarticSmoothingProfile x
  have hA : 0 ≤ A := integral_nonneg quarticSmoothingProfile_nonneg
  refine ⟨2*A/c^2, by positivity, ?_⟩
  intro ε hε
  let s := ε/c
  have hs : 0 < s := div_pos hε hc
  let g (p k : FourierTorus) := Real.log (1+(s / dist k p)^4)/4
  let e (k : FourierTorus) := rgQuarticLogRegularization ε (D k) - Real.log ‖D k‖
  have hD : Continuous D := rgDressedFourierDispersion_continuous F y
  have he : Measurable e := by unfold e rgQuarticLogRegularization; fun_prop
  have hbound (k : FourierTorus) (h₁ : k ≠ p₁) (h₂ : k ≠ p₂) :
      0 ≤ e k ∧ e k ≤ g p₁ k + g p₂ k := by
    have hnorm : 0 < ‖D k‖ :=
      mul_pos hc (lt_min (dist_pos.mpr h₁) (dist_pos.mpr h₂)) |>.trans_le (hlo k)
    have hn : D k ≠ 0 := norm_pos_iff.mp hnorm
    have hlo' : c * min (dist k p₁) (dist k p₂) ≤ ‖D k‖ := hlo k
    refine ⟨(rgQuarticLogRegularization_sub_logNorm ε hn).1, ?_⟩
    unfold e
    rw [rgQuarticLogRegularization_sub_logNorm_eq ε hn]
    have hlog (p : FourierTorus) (hp : 0 < dist k p) (h : c*dist k p ≤ ‖D k‖) :
        Real.log (1+(ε/‖D k‖)^4)/4 ≤ g p k := by
      have hh := div_le_div_of_nonneg_left hε.le (mul_pos hc hp) h
      rw [← div_div] at hh
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact Real.log_le_log (by positivity) (add_le_add (le_refl 1)
        (pow_le_pow_left₀ (by positivity) hh 4))
    have hg (p : FourierTorus) : 0 ≤ g p k := div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)
    rcases le_total (dist k p₁) (dist k p₂) with h | h
    · apply (hlog p₁ (dist_pos.mpr h₁) ?_).trans (le_add_of_nonneg_right (hg p₂))
      simpa only [min_eq_left h] using hlo'
    · apply (hlog p₂ (dist_pos.mpr h₂) ?_).trans (le_add_of_nonneg_left (hg p₁))
      simpa only [min_eq_right h] using hlo'
  have ha (p : FourierTorus) : ∀ᵐ k : FourierTorus ∂volume, k ≠ p := by
    rw [ae_iff]
    rw [show {k : FourierTorus | ¬k ≠ p} = {p} by ext k; simp, Measure.volume_eq_prod]
    obtain ⟨p₁, p₂⟩ := p
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, ← Metric.closedBall_zero (x := p₁),
      AddCircle.volume_closedBall]
    simp
  have hae : ∀ᵐ k : FourierTorus ∂volume, 0 ≤ e k ∧ e k ≤ g p₁ k + g p₂ k := by
    filter_upwards [ha p₁, ha p₂] with k h₁ h₂ using hbound k h₁ h₂
  obtain ⟨hi₁, hb₁⟩ := rgQuarticSmoothingProfile_torusIntegral p₁ hs
  obtain ⟨hi₂, hb₂⟩ := rgQuarticSmoothingProfile_torusIntegral p₂ hs
  have hei : Integrable e := (hi₁.add hi₂).mono' he.aestronglyMeasurable (by
    filter_upwards [hae] with k hk
    simpa only [Real.norm_eq_abs, abs_of_nonneg hk.1, Pi.add_apply] using hk.2)
  have hsm : Continuous (fun k => rgQuarticLogRegularization ε (D k)) := by
    have hc : Continuous (fun k => (Complex.normSq (D k))^2 + ε^4) :=
      ((Complex.continuous_normSq.comp hD).pow 2).add continuous_const
    exact (hc.log (fun _ => by positivity)).div_const 4
  have hsmi : Integrable (fun k => rgQuarticLogRegularization ε (D k)) volume :=
    hsm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlogi : Integrable (fun k => Real.log ‖D k‖) := by
    convert hsmi.sub hei using 1
    funext k
    dsimp [e]
    ring
  have heq : (∫ k, rgQuarticLogRegularization ε (D k)) - (∫ k, Real.log ‖D k‖) =
      ∫ k, e k := (integral_sub hsmi hlogi).symm
  refine ⟨hlogi, ?_, ?_⟩
  · rw [heq]
    exact integral_nonneg_of_ae (hae.mono fun _ h => h.1)
  · rw [heq]
    calc
      _ ≤ ∫ k, g p₁ k + g p₂ k := integral_mono_ae hei (hi₁.add hi₂) (hae.mono fun _ h => h.2)
      _ = (∫ k, g p₁ k) + ∫ k, g p₂ k := integral_add hi₁ hi₂
      _ ≤ s^2*A + s^2*A := add_le_add hb₁ hb₂
      _ = _ := by dsimp [s]; rw [div_pow]; ring

end TiltedIsing.Impl.Transfer
end
