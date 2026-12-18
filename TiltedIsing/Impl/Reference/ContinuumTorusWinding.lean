-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumTorusLine
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import Mathlib.Tactic

/-! # Weighted wrapping error on the native receiving shell -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

open scoped Classical in
private theorem enorm_tsum_sub_at_zero_le {f : ℤ × ℤ → ℂ} :
    ‖(∑' n, f n) - f 0‖ₑ ≤ ∑' n, if n = 0 then 0 else ‖f n‖ₑ := by
  by_cases h : (∑' n, if n = 0 then 0 else ‖f n‖ₑ) = ⊤
  · rw [h]
    exact le_top
  · have hf : Summable (fun n => ‖f n‖) := tsum_enorm_ne_top_iff_summable_norm.mp (by
      rw [ENNReal.tsum_eq_add_tsum_ite 0]
      refine ENNReal.add_ne_top.mpr ⟨enorm_ne_top, ?_⟩
      convert h using 2
      funext n
      by_cases hn : n = 0 <;> simp [hn])
    rw [hf.of_norm.tsum_eq_add_tsum_ite 0, add_sub_cancel_left]
    exact enorm_tsum_le_tsum_enorm.trans_eq (tsum_congr (fun n => by split_ifs <;> simp_all))

private theorem halfSide_le_norm_nonzero_image {L : ℝ} (hL : 0 < L) {x : ℝ × ℝ}
    (hx : ‖x‖ ≤ L / 2) {a : ℤ × ℤ} (ha : a ≠ 0) :
    L / 2 ≤ ‖x + referenceUV_imageDisplacement L a‖ := by
  have h (y : ℝ) (hy : |y| ≤ L / 2) (n : ℤ) (hn : n ≠ 0) : L / 2 ≤ |y + L * n| := by
    have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hp := mul_le_mul_of_nonneg_left hn' hL.le
    have hb := abs_sub (y + L * n) y
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hL] at hb
    linarith
  have hx₁ : |x.1| ≤ L / 2 := (Real.norm_eq_abs x.1) ▸ (norm_fst_le x).trans hx
  have hx₂ : |x.2| ≤ L / 2 := (Real.norm_eq_abs x.2) ▸ (norm_snd_le x).trans hx
  rcases not_and_or.mp (mt (fun H : a.1 = 0 ∧ a.2 = 0 => Prod.ext H.1 H.2) ha) with h₁ | h₂
  · refine (h x.1 hx₁ a.1 h₁).trans ?_
    have hnorm := norm_fst_le (x + referenceUV_imageDisplacement L a)
    simpa only [referenceUV_imageDisplacement, Prod.fst_add, Real.norm_eq_abs] using hnorm
  · refine (h x.2 hx₂ a.2 h₂).trans ?_
    have hnorm := norm_snd_le (x + referenceUV_imageDisplacement L a)
    simpa only [referenceUV_imageDisplacement, Prod.snd_add, Real.norm_eq_abs] using hnorm

/-- On the central cell the signed torus-minus-plane line is bounded
in the receiving norm by the weighted planar mass outside half the
period. The zero image cancels before taking the norm, and unfolding
charges only the exterior mass (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem absorbedTorusShell_weighted_winding_le (P : GMT20Parameters)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (j : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) (w : ℤˣ) {κ t : ℝ} (hκ : 0 ≤ κ) :
    let W (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0)
    let G := shellInverseFourierInterpolation (P.shellMultiplier c j z w)
    (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
      W x * ‖P.positionPropagator c L j z w x - G x‖ₑ) ≤
      ∫⁻ x in {x | L / 2 ≤ ‖x‖}, W x * ‖G x‖ₑ := by
  intro W G
  let Out := {x : ℝ × ℝ | L / 2 ≤ ‖x‖}
  let M (x : ℝ × ℝ) := W x * ‖G x‖ₑ
  have hOut : MeasurableSet Out := measurableSet_le measurable_const continuous_norm.measurable
  have hW : Measurable W := by
    unfold W referenceUV_steinerEdgeWeight
    simp only [dist_zero_right]
    exact (by fun_prop : Continuous (fun x : ℝ × ℝ =>
      (1 + ‖t • x‖)^2 * Real.exp (2 * κ * √‖t • x‖))).measurable.ennreal_ofReal
  have hM : Measurable M := hW.mul (P.continuous_planarShell_scale c hc j hz w).measurable.enorm
  have hWmono {x y : ℝ × ℝ} (hxy : ‖x‖ ≤ ‖y‖) : W x ≤ W y := by
    apply ENNReal.ofReal_le_ofReal
    simp only [referenceUV_steinerEdgeWeight, dist_zero_right, norm_smul, Real.norm_eq_abs]
    gcongr
  calc
    _ ≤ ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2), ∑' n : ℤ × ℤ,
        Out.indicator M (x + referenceUV_imageDisplacement L n) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) measurableSet_closedBall] with x hx
      have hx' : ‖x‖ ≤ L / 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      let f (n : ℤ × ℤ) := imageSign n * G (x - referenceUV_imageDisplacement L n)
      have hzero : referenceUV_imageDisplacement L 0 = 0 := by
        apply Prod.ext <;> simp [referenceUV_imageDisplacement]
      have hf : f 0 = G x := by simp [f, imageSign, hzero]
      have hF : P.positionPropagator c L j z w x = ∑' n, f n :=
        P.positionPropagator_eq_image c hc hL j z w (P.contDiff_shellMultiplier c hc j hz w) x
      rw [hF, ← hf]
      refine (mul_le_mul' le_rfl (enorm_tsum_sub_at_zero_le (f := f))).trans ?_
      rw [← ENNReal.tsum_mul_left]
      conv_lhs => rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
      apply ENNReal.tsum_le_tsum
      intro n
      rw [Equiv.neg_apply]
      by_cases hn : n = 0
      · simp [hn]
      have he : x - referenceUV_imageDisplacement L (-n) = x + referenceUV_imageDisplacement L n := by
        apply Prod.ext <;> simp [referenceUV_imageDisplacement, mul_neg, sub_neg_eq_add]
      have hy := halfSide_le_norm_nonzero_image hL hx' hn
      have hy' : x + referenceUV_imageDisplacement L n ∈ Out := hy
      rw [ite_eq_right (neg_ne_zero.mpr hn), Set.indicator_of_mem hy']
      unfold f M
      rw [he, enorm_mul, ← ofReal_norm (imageSign _), norm_imageSign, ENNReal.ofReal_one, one_mul]
      exact mul_le_mul' (hWmono (hx'.trans hy)) le_rfl
    _ = ∫⁻ x, Out.indicator M x :=
      lintegral_square_images_eq L hL (Out.indicator M) (hM.indicator hOut)
    _ = _ := lintegral_indicator hOut M

/-- A positive reserve in the Steiner weight gives a stretched-exponential
bound on the integrated wrapping error at the actual shell scale. -/
theorem absorbedTorusShell_weighted_winding_decay (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B a κ₀ : ℝ, 0 < B ∧ 0 < a ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (L κ t : ℝ),
        0 < L → 0 ≤ κ → κ ≤ κ₀ → 0 ≤ t →
        let s := ((2 : ℝ) ^ j)⁻¹
        t ≤ s →
        (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
            ‖P.positionPropagator c L j z w x -
              shellInverseFourierInterpolation (P.shellMultiplier c j z w) x‖ₑ) ≤
          ENNReal.ofReal (B / s * Real.exp (-a * √(s * (L / 2)))) := by
  obtain ⟨A, a, hA, ha, hdecay⟩ := absorbedPlanarShell_decay P hc
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay (d := a / 2) (by positivity)
  refine ⟨A * I, a / 2, (a / 2) / 4, mul_pos hA hI, by positivity, by positivity, ?_⟩
  intro j z hz w L κ t hL hκ hk ht s hts
  let W (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0)
  let G := shellInverseFourierInterpolation (P.shellMultiplier c j z w)
  let f (x : ℝ × ℝ) := ENNReal.ofReal (A * s * Real.exp (-(a / 2) * √(s * ‖x‖)))
  let tail := Real.exp (-(a / 2) * √(s * (L / 2)))
  have hs : 0 < s := by unfold s; positivity
  have hmass' : (∫⁻ x, W x * f x) ≤ ENNReal.ofReal (A * s * I / s ^ 2) :=
    hmass hs (mul_nonneg hA.le hs.le) hκ hk ht hts f (fun _ => le_rfl)
  refine (absorbedTorusShell_weighted_winding_le P hc hL j
    (hz.trans_lt (by norm_num)) w hκ).trans ?_
  calc
    _ ≤ ∫⁻ x in {x : ℝ × ℝ | L / 2 ≤ ‖x‖}, W x * f x * ENNReal.ofReal tail := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ)))
        (measurableSet_le measurable_const continuous_norm.measurable :
          MeasurableSet {x : ℝ × ℝ | L / 2 ≤ ‖x‖})] with x hx
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      refine (hdecay j z hz w x).trans ?_
      have htail : Real.exp (-(a / 2) * √(s * ‖x‖)) ≤ tail := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx hs.le)) (by linarith)
      rw [show -a * √(s * ‖x‖) = (-(a / 2) * √(s * ‖x‖)) + (-(a / 2) * √(s * ‖x‖)) by ring,
        Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ ∫⁻ x, W x * f x * ENNReal.ofReal tail := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = (∫⁻ x, W x * f x) * ENNReal.ofReal tail :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := (mul_le_mul' hmass' le_rfl).trans_eq (by
      rw [← ENNReal.ofReal_mul (by positivity), show A * s * I / s ^ 2 = A * I / s by field_simp])

end TiltedIsing.Impl.Reference.Packet7R1
