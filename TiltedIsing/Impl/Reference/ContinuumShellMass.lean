-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumShellScaling
public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import TiltedIsing.Impl.Reference.ContinuumShellJets
import TiltedIsing.Impl.Reference.NativeInsertion
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleShell
import TiltedIsing.Impl.Reference.GMT17PureLocalGridDecay
import TiltedIsing.Impl.Reference.GMT17PureLocalShellSmooth
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContinuousShell
import TiltedIsing.Impl.RG.InfraredCovarianceSymbolDecay
import TiltedIsing.Impl.RG.ReferenceUVShellMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Spatial mass of the complex absorbed planar spanning line -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters MeasureTheory
open scoped ENNReal FourierTransform

private theorem absorbedShellMultiplier_unit_support (P : GMT20Parameters) {c : ℝ}
    (hc : 0 < c) (w : ℤˣ) (z : ℂ) :
    Function.support (P.shellMultiplier c 0 z w) ⊆ Metric.closedBall 0 c := by
  intro q hq
  have hχ : P.irShell c 0 q ≠ 0 := by
    intro h
    exact hq (by simp [GMT20Parameters.shellMultiplier, GMT20Parameters.absorbedShell, h])
  have hplane : planeNorm q < c := by
    by_contra! h
    exact hχ (P.irShell_zero_eq_zero_of_le c hc h)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le ((abs_fst_le_planeNorm q).trans hplane.le) ((abs_snd_le_planeNorm q).trans hplane.le)

private theorem absorbedPlanarShell_decay_chirality (P : GMT20Parameters) {c : ℝ}
    (hc : 0 < c) (w : ℤˣ) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ x : ℝ × ℝ,
        let s := ((2 : ℝ) ^ j)⁻¹
        ‖shellInverseFourierInterpolation (P.shellMultiplier c j z w) x‖ ≤
          A * s * Real.exp (-a * √(s * ‖x‖)) := by
  obtain ⟨B, R, hB, hR, hj⟩ := absorbedShellMultiplier_unit_coordinateJets P hc w
  obtain ⟨A, a, hA, ha, hb⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) c) (isCompact_closedBall _ _) B R hB hR
  refine ⟨((2 * Real.pi) ^ 2)⁻¹ * A, a / Real.sqrt (2 * Real.pi * Real.sqrt 2),
    by positivity, by positivity, fun j z hz x => ?_⟩
  let s := ((2 : ℝ) ^ j)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have hbound := hb (P.shellMultiplier c 0 z w) (hj z hz).1
    (absorbedShellMultiplier_unit_support P hc w z)
    (fun n q => by simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using (hj z hz).2 n 0 q)
    (fun n q => by simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using (hj z hz).2 0 n q)
  dsimp only
  rw [absorbedPlanarShell_eq_rescaled]
  refine (by simpa only [pow_one] using infrared_scaledInverse_bound hA ha hbound s hs 1 x :
    ‖(s : ℂ) * shellInverseFourierInterpolation (P.shellMultiplier c 0 z w) (s • x)‖ ≤ _).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr
    (show 0 ≤ a / Real.sqrt (2 * Real.pi * Real.sqrt 2) by positivity))
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (momentumProductNorm_le x) hs.le)

/-- Both chiralities of the actual absorbed planar covariance have a common
stretched-exponential envelope at their own shell scale (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedPlanarShell_decay (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (x : ℝ × ℝ),
        let s := ((2 : ℝ) ^ j)⁻¹
        ‖shellInverseFourierInterpolation (P.shellMultiplier c j z w) x‖ ≤
          A * s * Real.exp (-a * √(s * ‖x‖)) := by
  obtain ⟨A, a, hA, ha, hp⟩ := absorbedPlanarShell_decay_chirality P hc 1
  obtain ⟨B, b, hB, hb, hm⟩ := absorbedPlanarShell_decay_chirality P hc (-1)
  refine ⟨max A B, min a b, hA.trans_le (le_max_left _ _), lt_min ha hb, fun j z hz w x => ?_⟩
  let s := ((2 : ℝ) ^ j)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have compare {C d : ℝ} (hC : 0 < C) (hC' : C ≤ max A B) (hd : min a b ≤ d) :
      C * s * Real.exp (-d * √(s * ‖x‖)) ≤
        max A B * s * Real.exp (-(min a b) * √(s * ‖x‖)) := by
    gcongr
  rcases Int.units_eq_one_or w with h | h
  · subst w
    exact (hp j z hz x).trans (compare hA (le_max_left _ _) (min_le_left _ _))
  · subst w
    exact (hm j z hz x).trans (compare hB (le_max_right _ _) (min_le_right _ _))

private theorem weightedShellMass_of_decay {d : ℝ} (hd : 0 < d) :
    ∃ I : ℝ, 0 < I ∧ ∀ {s A κ t : ℝ}, 0 < s → 0 ≤ A →
      0 ≤ κ → κ ≤ d / 4 → 0 ≤ t → t ≤ s → ∀ f : (ℝ × ℝ) → ℝ≥0∞,
      (∀ x, f x ≤ ENNReal.ofReal (A * Real.exp (-d * √(s * ‖x‖)))) →
      (∫⁻ x, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) * f x) ≤
        ENNReal.ofReal (A * I / s ^ 2) := by
  let G (x : ℝ × ℝ) := (1 + ‖x‖)^2 * Real.exp (-(d / 2) * √‖x‖)
  let J := ∫ x, G x
  have hG : Integrable G := referenceUV_planar_weight_integrable (d / 2) (by positivity)
  have hJ : 0 ≤ J := integral_nonneg (fun _ => by unfold G; positivity)
  refine ⟨J + 1, by positivity, ?_⟩
  intro s A κ t hs hA hκ hκ₀ ht hts f hf
  let H (x : ℝ × ℝ) := A * G (s • x)
  have hH : Integrable H := (hG.comp_smul hs.ne').const_mul _
  have hH₀ (x : ℝ × ℝ) : 0 ≤ H x := by unfold H G; positivity
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (H x) := by
      apply lintegral_mono
      intro x
      have hnorm : ‖t • x‖ ≤ s * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_right hts (norm_nonneg _)
      have hexp : 2 * κ * √‖t • x‖ ≤ (d / 2) * √(s * ‖x‖) :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      refine (mul_le_mul' le_rfl (hf x)).trans ?_
      rw [← ENNReal.ofReal_mul (by unfold referenceUV_steinerEdgeWeight; positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [referenceUV_steinerEdgeWeight, dist_zero_right]
      calc
        _ ≤ ((1 + s * ‖x‖)^2 * Real.exp ((d / 2) * √(s * ‖x‖))) *
              (A * Real.exp (-d * √(s * ‖x‖))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
            (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by positivity)
        _ = H x := by
          unfold H G
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs,
            show -(d / 2) * √(s * ‖x‖) = d / 2 * √(s * ‖x‖) + -d * √(s * ‖x‖) by ring,
            Real.exp_add]
          ring
    _ = ENNReal.ofReal (A * J / s ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hH (ae_of_all _ hH₀)]
      unfold H
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le),
        show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change ENNReal.ofReal (A * ((s ^ 2)⁻¹ * J)) = _
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      gcongr
      linarith

/-- One spanning edge costs at most `B / s` in the continuum receiving
norm. The Steiner weight may use the incoming shell scale or any
smaller scale, including the outgoing scale `s / 2` (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedPlanarShell_weightedMass (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (κ t : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ t →
        let s := ((2 : ℝ) ^ j)⁻¹
        t ≤ s →
        (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
          ‖shellInverseFourierInterpolation (P.shellMultiplier c j z w) x‖ₑ) ≤
          ENNReal.ofReal (B / s) := by
  obtain ⟨A, a, hA, ha, hdecay⟩ := absorbedPlanarShell_decay P hc
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay ha
  refine ⟨A * I, a / 4, by positivity, by positivity, ?_⟩
  intro j z hz w κ t hκ hκ₀ ht s hts
  have hs : 0 < s := by dsimp [s]; positivity
  refine (hmass hs (show 0 ≤ A * s by positivity) hκ hκ₀ ht hts _ (fun x => ?_)).trans_eq ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hdecay j z hz w x)
  · congr 1
    field_simp

private theorem shellRescaled_absorbed_eq (P : GMT20Parameters) (c : ℝ)
    (j : ℕ) (z : ℂ) (w : ℤˣ) :
    shellRescaledMultiplier (P.shellMultiplier c j z w) (((2 : ℝ) ^ j)⁻¹) =
      P.shellMultiplier c 0 z w := by
  induction j with
  | zero =>
    funext q
    simp [shellRescaledMultiplier]
  | succ j ih =>
    funext q
    let s := ((2 : ℝ) ^ j)⁻¹
    have hs : ((2 : ℝ) ^ (j + 1))⁻¹ = (1 / 2) * s := by simp [s, pow_succ, mul_inv_rev]
    have hsmul (q : ℝ × ℝ) : (1 / 2 : ℝ) • q = (q.1 / 2, q.2 / 2) := by
      ext <;> simp [div_eq_mul_inv, mul_comm]
    have he := congrFun ih q
    unfold shellRescaledMultiplier at he ⊢
    have hline : P.shellMultiplier c (j + 1) z w ((s • q).1 / 2, (s • q).2 / 2) =
        2 * P.shellMultiplier c j z w (s • q) := shellLine_halve P c j z w (s • q)
    change (s : ℂ) * P.shellMultiplier c j z w (s • q) = _ at he
    rw [hs, ← smul_smul, hsmul, hline, ← he, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    congr 1
    ring

private theorem absorbedPlanarShell_coordinateDecay_chirality (P : GMT20Parameters) {c : ℝ}
    (hc : 0 < c) (w : ℤˣ) (a b : ℕ) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ x : ℝ × ℝ,
      let s := ((2 : ℝ) ^ j)⁻¹
      ‖shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w)) (a, b) x‖ ≤
        A * s ^ (1 + (a + b)) * Real.exp (-d * √(s * ‖x‖)) := by
  obtain ⟨B, R, hB, hR, hj⟩ := absorbedShellMultiplier_unit_coordinateJets P hc w
  obtain ⟨A, d, hA, hd, hb⟩ := shellRescaled_momentumPower_uniform_fourier_decay c B R hc hB hR a b
  refine ⟨((2 * Real.pi) ^ 2)⁻¹ * A, d / Real.sqrt (2 * Real.pi * Real.sqrt 2),
    by positivity, by positivity, fun j z hz x => ?_⟩
  let s := ((2 : ℝ) ^ j)⁻¹
  have hs : 0 < s := by positivity
  have hz' : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have hf := P.contDiff_shellMultiplier c hc j hz' w
  have hcompact := P.hasCompactSupport_shellMultiplier c hc j z w
  have hbound := hb (P.shellMultiplier c 0 z w) (hj z hz).1
    (absorbedShellMultiplier_unit_support P hc w z) (fun q u v => (hj z hz).2 u v q)
  change _ ≤ _ * s ^ _ * _
  rw [shellInverseFourierInterpolation_multiPartial_rescaled hf hcompact s hs,
    shellRescaled_absorbed_eq P c j z w]
  refine (infrared_scaledInverse_bound hA hd hbound s hs (1 + (a + b)) x).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (momentumProductNorm_le x) hs.le)

/-- A derivative of a signed absorbed shell line carries one extra
power of the shell radius. The estimate includes the full complex
dressing, at the same ratio in the derivative and the original line
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedPlanarShell_coordinateDecay (P : GMT20Parameters) {c : ℝ}
    (hc : 0 < c) (a b : ℕ) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (x : ℝ × ℝ),
      let s := ((2 : ℝ) ^ j)⁻¹
      ‖shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w)) (a, b) x‖ ≤
        A * s ^ (1 + (a + b)) * Real.exp (-d * √(s * ‖x‖)) := by
  obtain ⟨A, d, hA, hd, hp⟩ := absorbedPlanarShell_coordinateDecay_chirality P hc 1 a b
  obtain ⟨B, e, hB, he, hm⟩ := absorbedPlanarShell_coordinateDecay_chirality P hc (-1) a b
  refine ⟨max A B, min d e, hA.trans_le (le_max_left _ _), lt_min hd he, fun j z hz w x => ?_⟩
  let s := ((2 : ℝ) ^ j)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have compare {C f : ℝ} (hC : 0 < C) (hC' : C ≤ max A B) (hf : min d e ≤ f) :
      C * s ^ (1 + (a + b)) * Real.exp (-f * √(s * ‖x‖)) ≤
        max A B * s ^ (1 + (a + b)) * Real.exp (-(min d e) * √(s * ‖x‖)) := by
    gcongr
  rcases Int.units_eq_one_or w with h | h
  · subst w
    exact (hp j z hz x).trans (compare hA (le_max_left _ _) (min_le_left _ _))
  · subst w
    exact (hm j z hz x).trans (compare hB (le_max_right _ _) (min_le_right _ _))

/-- The first spatial derivative, viewed as a linear map on the
displaced leg, has the common scale-square envelope. Its input is the
actual displacement vector used for localization (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem absorbedPlanarShell_fderiv_decay (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (x : ℝ × ℝ),
      let s := ((2 : ℝ) ^ j)⁻¹
      ‖fderiv ℝ (shellInverseFourierInterpolation (P.shellMultiplier c j z w)) x‖ ≤
        A * s ^ 2 * Real.exp (-d * √(s * ‖x‖)) := by
  obtain ⟨A, d, hA, hd, h₁⟩ := absorbedPlanarShell_coordinateDecay P hc 1 0
  obtain ⟨B, e, hB, he, h₂⟩ := absorbedPlanarShell_coordinateDecay P hc 0 1
  refine ⟨A + B, min d e, by positivity, lt_min hd he, ?_⟩
  intro j z hz w x s
  let G := shellInverseFourierInterpolation (P.shellMultiplier c j z w)
  let M := s ^ 2 * Real.exp (-(min d e) * √(s * ‖x‖))
  have hs : 0 < s := by positivity
  have hz' : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have hG₁ : ‖shellMultiPartial G (1, 0) x‖ ≤ A * s ^ 2 * Real.exp (-d * √(s * ‖x‖)) := h₁ j z hz w x
  have hG₂ : ‖shellMultiPartial G (0, 1) x‖ ≤ B * s ^ 2 * Real.exp (-e * √(s * ‖x‖)) := h₂ j z hz w x
  rw [mul_assoc]
  change ‖fderiv ℝ G x‖ ≤ (A + B) * M
  apply ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ (A + B) * M by dsimp [M]; positivity)
  intro v
  rw [show fderiv ℝ G x v = fderiv ℝ (shellMultiPartial G (0, 0)) x v by rfl]
  rw [shellInverseFourierInterpolation_jet_fderiv_apply
    (P.contDiff_shellMultiplier c hc j hz' w) (P.hasCompactSupport_shellMultiplier c hc j z w)]
  have h₁' : ‖shellMultiPartial G (1, 0) x‖ ≤ A * M := hG₁.trans (by
    dsimp only [M]
    rw [← mul_assoc]
    gcongr
    exact min_le_left d e)
  have h₂' : ‖shellMultiPartial G (0, 1) x‖ ≤ B * M := hG₂.trans (by
    dsimp only [M]
    rw [← mul_assoc]
    gcongr
    exact min_le_right d e)
  calc
    _ ≤ ‖v.1‖ * ‖shellMultiPartial G (1, 0) x‖ + ‖v.2‖ * ‖shellMultiPartial G (0, 1) x‖ := by
      simpa only [norm_smul] using norm_add_le
        (v.1 • shellMultiPartial G (1, 0) x) (v.2 • shellMultiPartial G (0, 1) x)
    _ ≤ ‖v‖ * (A * M) + ‖v‖ * (B * M) := by
      exact add_le_add (mul_le_mul (norm_fst_le _) h₁' (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_snd_le _) h₂' (norm_nonneg _) (norm_nonneg _))
    _ = (A + B) * M * ‖v‖ := by ring

/-- The derivative of the absorbed planar line has bounded weighted
spatial mass on the receiving scale. Its extra power of the radius
pays the first moment of the centered source (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedPlanarShell_fderiv_weightedMass (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (κ t : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ ((2 : ℝ) ^ j)⁻¹ →
        (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
          ‖fderiv ℝ (shellInverseFourierInterpolation (P.shellMultiplier c j z w)) x‖ₑ) ≤
            ENNReal.ofReal B := by
  obtain ⟨A, d, hA, hd, hdecay⟩ := absorbedPlanarShell_fderiv_decay P hc
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay hd
  refine ⟨A * I, d / 4, by positivity, by positivity, ?_⟩
  intro j z hz w κ t hκ hκ₀ ht hts
  let s := ((2 : ℝ) ^ j)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  refine (hmass hs (show 0 ≤ A * s ^ 2 by positivity) hκ hκ₀ ht hts _ (fun x => ?_)).trans_eq ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hdecay j z hz w x)
  · congr 1
    rw [mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hs.ne')]

end TiltedIsing.Impl.Reference.Packet7R1
