-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantComparison
import TiltedIsing.Impl.Transfer.DeletedDeterminantSmoothedUniformQuadrature
import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationEstimates
import TiltedIsing.Impl.Transfer.DeletedDeterminantNearZero
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # The deleted determinant over the matched parameter ball -/

public section

namespace TiltedIsing.Impl.Transfer

open Filter RG Set MeasureTheory
open scoped ContDiff ENNReal Pointwise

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
theorem rgDressedQuarticLog_integral_sub_logNorm_of_commonLowerBound
    {ι : Type*} (P : ι → PhysicalDispersionSetup)
    {c : ℝ} (hc : 0 < c)
    (hlo : ∀ i q, c * min
      (dist q (rgFourierProjection (physicalDispersionPlusCenter (P i))))
      (dist q (rgFourierProjection (physicalDispersionMinusCenter (P i)))) ≤
        ‖rgDressedFourierDispersion (P i) q‖)
    (hcontinuous : ∀ i, Continuous (rgDressedFourierDispersion (P i))) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ι),
      let D := rgDressedFourierDispersion (P y)
      ∀ ε : ℝ, 0 < ε →
      Integrable (fun k => Real.log ‖D k‖) ∧
      0 ≤ (∫ k, rgQuarticLogRegularization ε (D k)) - (∫ k, Real.log ‖D k‖) ∧
      (∫ k, rgQuarticLogRegularization ε (D k)) - (∫ k, Real.log ‖D k‖) ≤ C*ε^2 := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  let A := ∫ x : X, quarticSmoothingProfile x
  have hA : 0 ≤ A := integral_nonneg quarticSmoothingProfile_nonneg
  refine ⟨2*A/c^2, by positivity, ?_⟩
  intro y D ε hε
  let p₁ := rgFourierProjection (physicalDispersionPlusCenter (P y))
  let p₂ := rgFourierProjection (physicalDispersionMinusCenter (P y))
  let s := ε/c
  have hs : 0 < s := div_pos hε hc
  let g (p k : FourierTorus) := Real.log (1+(s / dist k p)^4)/4
  let e (k : FourierTorus) := rgQuarticLogRegularization ε (D k) - Real.log ‖D k‖
  have hD : Continuous D := hcontinuous y
  have he : Measurable e := by unfold e rgQuarticLogRegularization; fun_prop
  have hbound (k : FourierTorus) (h₁ : k ≠ p₁) (h₂ : k ≠ p₂) :
      0 ≤ e k ∧ e k ≤ g p₁ k + g p₂ k := by
    have hnorm : 0 < ‖D k‖ :=
      mul_pos hc (lt_min (dist_pos.mpr h₁) (dist_pos.mpr h₂)) |>.trans_le (hlo y k)
    have hn : D k ≠ 0 := norm_pos_iff.mp hnorm
    have hlo' : c * min (dist k p₁) (dist k p₂) ≤ ‖D k‖ := hlo y k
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

/-- The integral cost of regularizing the actual dressed logarithm is quadratic
in the smoothing radius. The two zeros have identical integrable rescaled
majorants, so the constant is independent of the grid and character. -/
theorem rgDressedQuarticLog_integral_sub_logNorm_uniform
    (F : DressedDispersionSourceExactZeroFamily) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : DressedSourceParameter F.s₀.1 F.bStar),
      let D := rgDressedFourierDispersion (F.physicalSetup y)
      ∀ ε : ℝ, 0 < ε →
      Integrable (fun k => Real.log ‖D k‖) ∧
      0 ≤ (∫ k, rgQuarticLogRegularization ε (D k)) - (∫ k, Real.log ‖D k‖) ∧
      (∫ k, rgQuarticLogRegularization ε (D k)) - (∫ k, Real.log ‖D k‖) ≤ C*ε^2 := by
  obtain ⟨c, hc, hlo⟩ := rgDressedFourierDispersion_globalLower_uniform F
  exact rgDressedQuarticLog_integral_sub_logNorm_of_commonLowerBound F.physicalSetup hc hlo
    (rgDressedFourierDispersion_continuous F)

private theorem rgTorusVolume_le_of_shape (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hT : rgTorusShapeNorm T ≤ H) :
    (rgTorusVolume T : ℝ) ≤ (H^2/2) * (T.scale : ℝ)^2 := by
  let B := T.basis
  let N : ℝ := T.scale
  let a : ℝ := B.a / N
  let b : ℝ := B.b / N
  let c : ℝ := B.c / N
  let d : ℝ := B.d / N
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hnorm : Real.sqrt (a^2+b^2+c^2+d^2) ≤ H :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hT
  have hnormSq : a^2+b^2+c^2+d^2 ≤ H^2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ a^2+b^2+c^2+d^2 by positivity),
      Real.sqrt_nonneg (a^2+b^2+c^2+d^2)]
  have hdet : |a*d-b*c| ≤ H^2/2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (a+d), sq_nonneg (a-d), sq_nonneg (b+c), sq_nonneg (b-c)]
  have he : a*d-b*c = ((B.a*B.d-B.b*B.c : ℤ) : ℝ)/N^2 := by
    simp only [a,b,c,d,Int.cast_sub,Int.cast_mul]
    field_simp
  rw [he, abs_div, abs_of_nonneg (sq_nonneg N)] at hdet
  have hv : (rgTorusVolume T : ℝ) = |((B.a*B.d-B.b*B.c : ℤ) : ℝ)| := by
    change (((B.a*B.d-B.b*B.c).natAbs : ℕ) : ℝ) = _
    rw [← Int.cast_abs]
    have h := congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs (B.a * B.d - B.b * B.c))
    simpa only [Int.cast_natCast] using h
  rw [hv]
  exact (div_le_iff₀ (by positivity : 0 < N^2)).mp hdet

/-- The source family's separation of the two simple zeros yields a positive
separation in the Fourier quotient metric, uniformly in the matched
parameter (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedFourierDispersion_centers_separated (F : DressedDispersionSourceExactZeroFamily) :
    ∃ δ > 0, ∀ y : DressedSourceParameter F.s₀.1 F.bStar,
      dist (rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup y)))
        (rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup y))) ≥ δ := by
  obtain ⟨δ, hδ, hsep⟩ := F.toSmall.uniformZeroSeparation
  refine ⟨δ / 2, by positivity, fun y => ?_⟩
  let a := physicalDispersionPlusCenter (F.physicalSetup y)
  let b := physicalDispersionMinusCenter (F.physicalSetup y)
  obtain ⟨u, hu, hnorm⟩ := exists_rgFourierProjection_norm_eq_dist
    (rgFourierProjection a) (rgFourierProjection b)
  rw [← hnorm]
  have he : rgFourierProjection (a-b) = rgFourierProjection u := by
    rw [hu]
    apply Prod.ext <;> simp [rgFourierProjection]
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change ((a.1-b.1 : ℝ) : AddCircle (2*Real.pi)) = u.1 at h₁
  change ((a.2-b.2 : ℝ) : AddCircle (2*Real.pi)) = u.2 at h₂
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h₁ h₂
  obtain ⟨m,hm⟩ := h₁
  obtain ⟨n,hn⟩ := h₂
  have hdist : momentumTorusDistance a b ≤ momentumNorm u := by
    unfold momentumTorusDistance
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨i,j,rfl⟩
      exact momentumNorm_nonneg _
    · refine ⟨m,n,?_⟩
      congr 1
      rw [zsmul_eq_mul] at hm hn
      apply Prod.ext
      · change u.1 = a.1-b.1-2*Real.pi*(m:ℝ)
        linarith
      · change u.2 = a.2-b.2-2*Real.pi*(n:ℝ)
        linarith
  have hprod : momentumNorm u ≤ 2 * ‖u‖ := by
    unfold momentumNorm
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h₁ : |u.1| ≤ ‖u‖ := by simpa only [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_left |u.1| |u.2|)
    have h₂ : |u.2| ≤ ‖u‖ := by simpa only [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_right |u.1| |u.2|)
    have hs₁ := pow_le_pow_left₀ (abs_nonneg u.1) h₁ 2
    have hs₂ := pow_le_pow_left₀ (abs_nonneg u.2) h₂ 2
    rw [sq_abs] at hs₁ hs₂
    nlinarith [sq_nonneg ‖u‖]
  have h := ((hsep y).trans hdist).trans hprod
  linarith

/-- Common separation, linear comparison and dispersion jets give common determinant
constants for an indexed family of physical setups (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedDeletedDeterminant_comparison_of_commonBounds
    {ι : Type*} (P : ι → PhysicalDispersionSetup) (H : ℝ) (hH : 0 < H)
    {δ c L J : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hL : 0 ≤ L) (hJ : 0 < J)
    (hsep : ∀ i, δ ≤ dist
      (rgFourierProjection (physicalDispersionPlusCenter (P i)))
      (rgFourierProjection (physicalDispersionMinusCenter (P i))))
    (hlo : ∀ i q, c * min
      (dist q (rgFourierProjection (physicalDispersionPlusCenter (P i))))
      (dist q (rgFourierProjection (physicalDispersionMinusCenter (P i)))) ≤
        ‖rgDressedFourierDispersion (P i) q‖)
    (hhi : ∀ i q, ‖rgDressedFourierDispersion (P i) q‖ ≤ L * min
      (dist q (rgFourierProjection (physicalDispersionPlusCenter (P i))))
      (dist q (rgFourierProjection (physicalDispersionMinusCenter (P i)))))
    (hcontinuous : ∀ i, Continuous (rgDressedFourierDispersion (P i)))
    (hsmooth : ∀ i, ContDiff ℝ 3 (physicalDressedDispersion (P i)))
    (hjet : ∀ i k (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (physicalDressedDispersion (P i)) k‖ ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (y : ι),
      let Q := P y
      let D := rgDressedFourierDispersion Q
      let p₁ := rgFourierProjection (physicalDispersionPlusCenter Q)
      let p₂ := rgFourierProjection (physicalDispersionMinusCenter Q)
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ (θ : ℝ × ℝ) (k₁ k₂ : FourierTorus),
        IsNearestRgMomentum T.basis θ p₁ k₁ → IsNearestRgMomentum T.basis θ p₂ k₂ →
        let scale := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
        C⁻¹ * scale ≤ ‖deletedDeterminant T.basis θ D k₁ k₂‖ ∧
          ‖deletedDeterminant T.basis θ D k₁ k₂‖ ≤ C * scale := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max (2*H) (4*Real.pi*H / δ))
  obtain ⟨A, hA, hgrid⟩ := rgDeletedGrid_log_eq_smoothed_sum_of_comparison hH hc hL
  obtain ⟨B, hB, hquad⟩ :=
    rgDressedQuarticLog_gridQuadrature_of_commonBounds P hc hJ hlo hsmooth hjet hH
  obtain ⟨E, hE, hint⟩ :=
    rgDressedQuarticLog_integral_sub_logNorm_of_commonLowerBound P hc hlo hcontinuous
  let R := E * (H^2/2) / (2*Real.pi)^2
  let C := A+B+R
  refine ⟨Real.exp C, Real.exp_pos _, N₀, ?_⟩
  intro y Q D p₁ p₂ T hT hN θ k₁ k₂ hk₁ hk₂
  let N : ℝ := T.scale
  have hNr : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hNrge : (N₀ : ℝ) ≤ N := by
    change (N₀ : ℝ) ≤ ((T.scale : ℕ) : ℝ)
    exact_mod_cast hN
  have hlarge := hN₀.trans_le hNrge
  have hlarge₁ : 2*H < N := (le_max_left _ _).trans_lt hlarge
  have hlarge₂ : 4*Real.pi*H / δ < N := (le_max_right _ _).trans_lt hlarge
  have hsepN : 2 * (2*Real.pi * (H/N)) < dist p₁ p₂ := by
    have h : 4*Real.pi*H/N < δ :=
      (div_lt_iff₀ hNr).mpr (by linarith [(div_lt_iff₀ hδ).mp hlarge₂])
    convert h.trans_le (hsep y) using 1
    ring
  have hne := nearestRgMomentum_ne_of_separated_zeros T hT θ hsepN hk₁ hk₂
  have hzero (q) : D q = 0 → q = p₁ ∨ q = p₂ :=
    fun hz => by
      by_contra! h
      have hl : 0 < c * min (dist q p₁) (dist q p₂) :=
        mul_pos hc (lt_min (dist_pos.mpr h.1) (dist_pos.mpr h.2))
      have hb := hlo y q
      change c * min (dist q p₁) (dist q p₂) ≤ ‖D q‖ at hb
      rw [hz, norm_zero] at hb
      exact hl.not_ge hb
  have hDt := (deletedDeterminant_log_eq_sum_of_nearestRgMomentum T.basis θ D hzero hk₁ hk₂).1
  have hg := hgrid T hT θ D p₁ p₂ k₁ k₂ hk₁ hk₂ hne (hlo y) (hhi y)
  have hq := hquad y T hT hlarge₁ θ
  let f := fun k => rgQuarticLogRegularization N⁻¹ (D k)
  let l := fun k => Real.log ‖D k‖
  let G := ∑ k ∈ rgMomentumGrid T.basis θ, f k
  let V : ℝ := rgTorusVolume T
  let area := (2*Real.pi)^2
  let b := (V/area) * ∫ k, f k
  let p := dispersionPressure D
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have ha : 0 < area := by dsimp [area]; positivity
  have hp : p = (∫ k, l k)/area :=
    dispersionPressure_eq_fourierTorusIntegral D (hcontinuous y).measurable
  have he := hint y N⁻¹ (inv_pos.mpr hNr)
  have heq : b - V*p = (V/area) * ((∫ k, f k) - ∫ k, l k) := by
    rw [hp]
    dsimp [b]
    ring
  have hEbound : |b - V*p| ≤ R := by
    rw [heq, abs_of_nonneg (mul_nonneg (div_nonneg hv ha.le) he.2.1)]
    refine (mul_le_mul_of_nonneg_left he.2.2 (div_nonneg hv ha.le)).trans ?_
    have hVN : V / N^2 ≤ H^2/2 := (div_le_iff₀ (by positivity)).mpr (rgTorusVolume_le_of_shape T H hH hT)
    calc
      (V/area) * (E*N⁻¹^2) = (E/area) * (V/N^2) := by rw [inv_pow]; ring
      _ ≤ E/area * (H^2/2) := mul_le_mul_of_nonneg_left hVN (div_nonneg hE ha.le)
      _ = R := by dsimp [R,area]; ring
  let L := Real.log ‖deletedDeterminant T.basis θ D k₁ k₂‖
  have hg' : |L - (2*Real.log N + G)| ≤ A := hg
  have hq' : |G-b| ≤ B := hq
  have hlog : |L - V*p - 2*Real.log N| ≤ C := by
    rw [show L - V*p - 2*Real.log N =
      (L-(2*Real.log N+G)) + (G-b) + (b-V*p) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hg' hq')) hEbound)
  exact deletedDeterminant_comparison_of_logQuadrature hDt T.scale.pos hlog

/-- Statement for eq. (5.46) [`eq:deleted-determinant-comparison`] (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]).
The matched members range over the source exact-two-zero family. The
pressure is the normalized Haar integral of the logarithm of this dispersion.
For shape bound H, the constants precede the matched parameter and every sufficiently large torus, every
shift and every choice of ties in the nearest-mode selection. Exactly those two
modes are deleted, including when either one lies at a zero on the grid. -/
theorem rgDressedDeletedDeterminant_comparison_uniform
    (F : DressedDispersionSourceExactZeroFamily) (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (y : DressedSourceParameter F.s₀.1 F.bStar),
      let P := F.physicalSetup y
      let D := rgDressedFourierDispersion P
      let p₁ := rgFourierProjection (physicalDispersionPlusCenter P)
      let p₂ := rgFourierProjection (physicalDispersionMinusCenter P)
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ (θ : ℝ × ℝ) (k₁ k₂ : FourierTorus),
        IsNearestRgMomentum T.basis θ p₁ k₁ → IsNearestRgMomentum T.basis θ p₂ k₂ →
        let scale := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
        C⁻¹ * scale ≤ ‖deletedDeterminant T.basis θ D k₁ k₂‖ ∧
          ‖deletedDeterminant T.basis θ D k₁ k₂‖ ≤ C * scale := by
  obtain ⟨δ, hδ, hsep⟩ := rgDressedFourierDispersion_centers_separated F
  obtain ⟨c, hc, hlo⟩ := rgDressedFourierDispersion_globalLower_uniform F
  obtain ⟨L, hL, hhi⟩ := rgDressedFourierDispersion_globalUpper F
  obtain ⟨J, hJ, hsmooth, hjet⟩ := rgDressedQuarticLog_jetConstant F
  exact rgDressedDeletedDeterminant_comparison_of_commonBounds F.physicalSetup H hH
    hδ hc hL.le hJ hsep hlo hhi (rgDressedFourierDispersion_continuous F) hsmooth hjet

/-- Statement for the prefactor clause of Lemma 5.38 [`lem:deleted-determinant-comparison`]. The actual last-mode data select the deleted modes and
carry the prefactor identity eq. (5.43) [`eq:last-mode-prefactor`]. The normalization is the
source's exp(V(p_D + Re Δ)). The same constant works for every unit twist
and every bounded shape of sufficiently large scale. -/
theorem rgDressedLastModePrefactor_comparison_uniform
    (F : DressedDispersionSourceExactZeroFamily)
    (H ρ : ℝ) (hH : 0 < H) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (z : DressedSourceParameter F.s₀.1 F.bStar),
      let D := rgDressedFourierDispersion (F.physicalSetup z)
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ (y : Fin 3 → ℂ) (Δ Z₀ : ℂ) (data : WitnessLastModeZeroSource T y D Δ Z₀ ρ),
        C⁻¹ * rgDeletedDeterminantNormalization T D Δ ≤ ‖data.prefactor‖ ∧
          ‖data.prefactor‖ ≤ C * rgDeletedDeterminantNormalization T D Δ := by
  obtain ⟨δ, hδ, hsep⟩ := rgDressedFourierDispersion_centers_separated F
  obtain ⟨C, hC, N₀, h⟩ := rgDressedDeletedDeterminant_comparison_uniform F H hH
  refine ⟨C * Real.exp ρ, by positivity, N₀, ?_⟩
  intro z D T hT hN y Δ Z₀ data
  let p₁ := rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup z))
  let p₂ := rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup z))
  have hne : p₁ ≠ p₂ := dist_pos.mp (hδ.trans_le (hsep z))
  let T' := rgKasteleynModeTorus T
  let θ := rgKasteleynModeShift T y
  have hshape : rgTorusShapeNorm T' ≤ H := (rgKasteleynModeTorus_shapeNorm T).trans_le hT
  have hv : rgTorusVolume T' = rgTorusVolume T := rgKasteleynModeBasis_volume T.basis
  have hzero (k : FourierTorus) : D k = 0 ↔ k = p₁ ∨ k = p₂ :=
    rgDressedFourierDispersion_zero_iff F z k
  have hplus := (hzero data.plusZero).mp ((data.zeros _).mpr (Or.inl rfl))
  have hminus := (hzero data.minusZero).mp ((data.zeros _).mpr (Or.inr rfl))
  have hdistinct : data.plusZero ≠ data.minusZero := by
    intro heq
    have h₁ := (data.zeros p₁).mp ((hzero _).mpr (Or.inl rfl))
    have h₂ := (data.zeros p₂).mp ((hzero _).mpr (Or.inr rfl))
    rw [← heq, or_self] at h₁ h₂
    exact hne (h₁.trans h₂.symm)
  let S := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
  let M := deletedDeterminant (rgKasteleynModeBasis T.basis) θ D data.plusMode data.minusMode
  have hgrid (u v : FourierTorus)
      (hu : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) θ p₁ u)
      (hv' : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) θ p₂ v) :
      let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) θ D u v
      C⁻¹ * S ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C*S := by
    intro Dt
    let S' := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T' * dispersionPressure D)
    have hb : C⁻¹ * S' ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C*S' := h z T' hshape hN θ u v hu hv'
    have he : S' = S := by dsimp only [S', S]; rw [hv]
    exact he ▸ hb
  have hM : C⁻¹ * S ≤ ‖M‖ ∧ ‖M‖ ≤ C*S := by
    rcases hplus with h₁ | h₁ <;> rcases hminus with h₂ | h₂
    · exact (hdistinct (h₁.trans h₂.symm)).elim
    · exact hgrid data.plusMode data.minusMode
        (h₁ ▸ data.plusMode_nearest) (h₂ ▸ data.minusMode_nearest)
    · have h := hgrid data.minusMode data.plusMode
        (h₂ ▸ data.minusMode_nearest) (h₁ ▸ data.plusMode_nearest)
      let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) θ D data.minusMode data.plusMode
      have hb : C⁻¹ * S ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C*S := h
      have he : Dt = M := by
        simp only [Dt, M, deletedDeterminant]
        rw [Finset.pair_comm]
      exact he ▸ hb
    · exact (hdistinct (h₁.trans h₂.symm)).elim
  exact norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hC hM.1 hM.2
    data.prefactor_formula

end TiltedIsing.Impl.Transfer
