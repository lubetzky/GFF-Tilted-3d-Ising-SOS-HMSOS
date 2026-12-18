-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Derivatives of the moving residual with a matched denominator margin -/

public section

namespace TiltedIsing.Impl.Transfer

/-- Statement for the first derivative of the residual in the proof of Proposition 5.37 [`prop:last-mode-source-formula`].
On a real line through a nonzero displacement, `u = z_{j+1} χ_j` and
`r = R_ω/(Z_j L_ω)`. The exact derivative keeps one curvature factor
or its derivative in each term. The bound therefore pays a cutoff derivative
with the curvature factor, with no smoothness at the Fermi point required. -/
theorem lastMode_logResidual_hasDerivAt_of_denominators
    (u r : ℝ → ℂ) (x : ℝ) (u' r' : ℂ)
    (hu : HasDerivAt u u' x) (hr : HasDerivAt r r' x)
    (hRne : 1 + r x ≠ 0) (hBne : 1 + r x + u x ≠ 0)
    (hu₀ : ‖u x‖ < 1) (hquot : ‖u x / (1 + r x)‖ < 1) :
    HasDerivAt (fun t => Complex.log (1 + u t / (1 + r t)) - Complex.log (1 + u t))
      (-(u' * r x) / ((1 + r x + u x) * (1 + u x)) -
        (u x * r') / ((1 + r x) * (1 + r x + u x))) x := by
  have hUne : 1 + u x ≠ 0 := by
    intro h
    have h' : u x = -1 := eq_neg_of_add_eq_zero_right h
    simp [h'] at hu₀
  have hslit₁ := Complex.mem_slitPlane_of_norm_lt_one hquot
  have hslit₂ := Complex.mem_slitPlane_of_norm_lt_one hu₀
  have hdiv := (hu.fun_div (hr.const_add 1) hRne).const_add 1
  have hlog₁ := (Complex.hasStrictFDerivAt_log_real hslit₁).hasFDerivAt.comp_hasDerivAt x hdiv
  have hlog₂ := (Complex.hasStrictFDerivAt_log_real hslit₂).hasFDerivAt.comp_hasDerivAt x (hu.const_add 1)
  have h := hlog₁.sub hlog₂
  simp only [Function.comp_def, smul_apply, one_apply_eq_self,
    smul_eq_mul] at h
  convert h using 1
  have he : 1 + u x / (1 + r x) = (1 + r x + u x) / (1 + r x) := by field_simp
  rw [he, inv_div]
  field_simp
  ring

/-- The residual in the proof of Proposition 5.37 [`prop:last-mode-source-formula`], restricted to a real line off the
Fermi point. The second derivative retains a curvature factor or one of
its derivatives in every term. The estimate also applies across the cutoff
boundary when the cutoff jets exist there. -/
theorem lastMode_logResidual_hasDerivAt_deriv_of_denominators
    (u r : ℝ → ℂ) (x : ℝ) (u₂ r₂ : ℂ)
    (hu : ∀ᶠ t in nhds x, DifferentiableAt ℝ u t)
    (hr : ∀ᶠ t in nhds x, DifferentiableAt ℝ r t)
    (hu₂ : HasDerivAt (deriv u) u₂ x) (hr₂ : HasDerivAt (deriv r) r₂ x)
    {K : ℝ} (hK : 0 < K) (hU : K⁻¹ ≤ ‖1 + u x‖)
    (hR : K⁻¹ ≤ ‖1 + r x‖) (hB : K⁻¹ ≤ ‖1 + r x + u x‖)
    (hu₀ : ‖u x‖ < 1) (hquot : ‖u x / (1 + r x)‖ < 1) :
    ∃ v : ℂ, HasDerivAt (deriv (fun t =>
        Complex.log (1 + u t / (1 + r t)) - Complex.log (1 + u t))) v x ∧
      ‖v‖ ≤ K^2 * (‖u₂‖ * ‖r x‖ + 2 * ‖deriv u x‖ * ‖deriv r x‖ + ‖u x‖ * ‖r₂‖) +
        (2 * K^3) * (‖deriv u x‖ * ‖r x‖ + ‖u x‖ * ‖deriv r x‖) *
          (‖deriv u x‖ + ‖deriv r x‖) := by
  let U : ℝ → ℂ := fun t => 1 + u t
  let R : ℝ → ℂ := fun t => 1 + r t
  let B : ℝ → ℂ := fun t => 1 + r t + u t
  let a : ℝ → ℂ := fun t => deriv u t * r t
  let b : ℝ → ℂ := fun t => u t * deriv r t
  have du := hu.self_of_nhds.hasDerivAt
  have dr := hr.self_of_nhds.hasDerivAt
  have dU : HasDerivAt U (deriv u x) x := du.const_add 1
  have dR : HasDerivAt R (deriv r x) x := dr.const_add 1
  have dB : HasDerivAt B (deriv r x + deriv u x) x := dR.add du
  have da := hu₂.mul dr
  have db := du.mul hr₂
  have inv_bound {z : ℂ} (hz : K⁻¹ ≤ ‖z‖) :
      z ≠ 0 ∧ ‖z⁻¹‖ ≤ K :=
    ⟨norm_pos_iff.mp ((inv_pos.mpr hK).trans_le hz), by
      rw [norm_inv, ← inv_inv K]
      exact inv_anti₀ (inv_pos.mpr hK) hz⟩
  obtain ⟨hneU, hiU⟩ := inv_bound hU
  obtain ⟨hneR, hiR⟩ := inv_bound hR
  obtain ⟨hneB, hiB⟩ := inv_bound hB
  let F : ℝ → ℂ := fun t =>
    -(a t * (B t)⁻¹ * (U t)⁻¹) - b t * (R t)⁻¹ * (B t)⁻¹
  have heq : deriv (fun t => Complex.log (1 + u t / (1 + r t)) -
      Complex.log (1 + u t)) =ᶠ[nhds x] F := by
    have huS := du.continuousAt.norm.eventually_lt continuousAt_const hu₀
    have hRn := (dr.const_add 1).continuousAt.eventually_ne hneR
    have hBn := ((dr.const_add 1).add du).continuousAt.eventually_ne hneB
    have hqs := (du.continuousAt.div (dr.const_add 1).continuousAt hneR).norm.eventually_lt
      continuousAt_const hquot
    filter_upwards [hu, hr, huS, hRn, hBn, hqs] with t ht hs ht₀ hRt hBt hqt
    rw [(lastMode_logResidual_hasDerivAt_of_denominators
      u r t _ _ ht.hasDerivAt hs.hasDerivAt hRt hBt ht₀ hqt).deriv]
    simp only [F, a, b, B, R, U, div_eq_mul_inv, mul_inv_rev, neg_mul]
    ring
  let A := u₂ * r x + deriv u x * deriv r x
  let D := deriv u x * deriv r x + u x * r₂
  let jU := deriv u x * (U x)⁻¹
  let jR := deriv r x * (R x)⁻¹
  let jB := (deriv r x + deriv u x) * (B x)⁻¹
  let v := -(A * (B x)⁻¹ * (U x)⁻¹) - D * (R x)⁻¹ * (B x)⁻¹ +
    (a x * (B x)⁻¹ * (U x)⁻¹ * (jB + jU) + b x * (R x)⁻¹ * (B x)⁻¹ * (jR + jB))
  have hF : HasDerivAt F v x := by
    have h := (((da.mul (dB.inv hneB)).mul (dU.inv hneU)).neg).sub
      ((db.mul (dR.inv hneR)).mul (dB.inv hneB))
    convert h using 1
    simp only [v, A, D, a, b, jU, jR, jB, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply]
    ring
  refine ⟨v, hF.congr_of_eventuallyEq heq, ?_⟩
  have hpack (w l m : ℂ) (hl : ‖l‖ ≤ K) (hm : ‖m‖ ≤ K) :
      ‖w * l * m‖ ≤ K^2 * ‖w‖ := by
    simp only [norm_mul]
    calc
      _ ≤ ‖w‖ * K * K := by gcongr
      _ = _ := by ring
  have hpack' (w : ℂ) : ‖w * (R x)⁻¹ * (B x)⁻¹‖ ≤ K^2 * ‖w‖ :=
    hpack w _ _ hiR hiB
  have hjU : ‖jU‖ ≤ K * ‖deriv u x‖ := by
    simpa only [jU, norm_mul, mul_comm] using mul_le_mul_of_nonneg_left hiU (norm_nonneg (deriv u x))
  have hjR : ‖jR‖ ≤ K * ‖deriv r x‖ := by
    simpa only [jR, norm_mul, mul_comm] using mul_le_mul_of_nonneg_left hiR (norm_nonneg (deriv r x))
  have hjB : ‖jB‖ ≤ K * (‖deriv u x‖ + ‖deriv r x‖) := by
    simp only [jB, norm_mul]
    calc
      _ ≤ (‖deriv r x‖ + ‖deriv u x‖) * K := by gcongr; exact norm_add_le _ _
      _ = _ := by ring
  have hj₁ : ‖jB + jU‖ ≤ (2 * K) * (‖deriv u x‖ + ‖deriv r x‖) := by
    nlinarith only [norm_add_le jB jU, hjB, hjU,
      mul_nonneg hK.le (norm_nonneg (deriv r x))]
  have hj₂ : ‖jR + jB‖ ≤ (2 * K) * (‖deriv u x‖ + ‖deriv r x‖) := by
    nlinarith only [norm_add_le jR jB, hjB, hjR,
      mul_nonneg hK.le (norm_nonneg (deriv u x))]
  have hA : ‖A‖ ≤ ‖u₂‖ * ‖r x‖ + ‖deriv u x‖ * ‖deriv r x‖ := by
    simpa [A, norm_mul] using norm_add_le (u₂ * r x) (deriv u x * deriv r x)
  have hD : ‖D‖ ≤ ‖deriv u x‖ * ‖deriv r x‖ + ‖u x‖ * ‖r₂‖ := by
    simpa [D, norm_mul] using norm_add_le (deriv u x * deriv r x) (u x * r₂)
  have h₁ := mul_le_mul (hpack (a x) _ _ hiB hiU) hj₁
    (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (hpack' (b x)) hj₂ (norm_nonneg _) (by positivity)
  dsimp only [v]
  calc
    _ ≤ ‖A * (B x)⁻¹ * (U x)⁻¹‖ + ‖D * (R x)⁻¹ * (B x)⁻¹‖ +
        (‖a x * (B x)⁻¹ * (U x)⁻¹ * (jB + jU)‖ +
          ‖b x * (R x)⁻¹ * (B x)⁻¹ * (jR + jB)‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_add_le _ _))
      simpa only [norm_neg] using norm_sub_le (-(A * (B x)⁻¹ * (U x)⁻¹)) _
    _ ≤ _ := by
      simp only [norm_mul] at h₁ h₂ ⊢
      have ha := hpack A _ _ hiB hiU
      have hb := hpack' D
      simp only [norm_mul] at ha hb
      simp only [a, b, norm_mul] at h₁ h₂
      simp only [a, b, norm_mul]
      calc
        _ ≤ (K^2 * (‖u₂‖ * ‖r x‖ + ‖deriv u x‖ * ‖deriv r x‖) +
            K^2 * (‖deriv u x‖ * ‖deriv r x‖ + ‖u x‖ * ‖r₂‖)) +
            ((K^2 * (‖deriv u x‖ * ‖r x‖)) *
              ((2 * K) * (‖deriv u x‖ + ‖deriv r x‖)) +
              (K^2 * (‖u x‖ * ‖deriv r x‖)) *
              ((2 * K) * (‖deriv u x‖ + ‖deriv r x‖))) :=
          add_le_add (add_le_add (ha.trans (by gcongr)) (hb.trans (by gcongr)))
            (add_le_add h₁ h₂)
        _ = _ := by ring

end TiltedIsing.Impl.Transfer
