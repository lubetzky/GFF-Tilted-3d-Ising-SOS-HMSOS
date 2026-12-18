-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalLowModeTransport
public import TiltedIsing.Impl.RG.DefsAnalytic
public import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
import TiltedIsing.Impl.RG.InfraredCovarianceSymbolJets
import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform

/-!
# An auxiliary Gevrey sampler for the Taylor representative

The sampler is an internal reconstruction multiplier. Its plateau contains
the entire retained set of the next shell, so using it on representative
fields leaves the signed shell computation unchanged. The physical
propagator still uses the prescribed profile, as in §5.4.1 [`sec:infrared-scales`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (c0 : ℝ)

/-- Auxiliary sampling profile, equal to one on the Euclidean ball
of radius `c₀/2` and zero outside the ball of radius `c₀`. -/
noncomputable def taylorSamplingProfile (q : ℝ × ℝ) : ℂ :=
  infraredExternalCutoffProfile ((2 / c0) • q)

theorem taylorSamplingProfile_eq_zero (hc : 0 < c0) {q : ℝ × ℝ} (hq : c0 ≤ planeNorm q) :
    taylorSamplingProfile c0 q = 0 := by
  unfold taylorSamplingProfile
  rw [infraredExternalCutoffProfile_zero]
  · norm_cast
  · change 2 ≤ planeNorm ((2 / c0) • q)
    rw [planeNorm_smul, abs_of_pos (by positivity), div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith

theorem taylorSamplingProfile_eq_one (hc : 0 < c0) {q : ℝ × ℝ} (hq : planeNorm q ≤ c0 / 2) :
    taylorSamplingProfile c0 q = 1 := by
  unfold taylorSamplingProfile
  rw [infraredExternalCutoffProfile_one]
  · norm_cast
  · rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / c0),
      div_mul_eq_mul_div, div_le_one hc]
    linarith [norm_le_planeNorm q]

/-- The auxiliary sampler is Gevrey-2. -/
theorem taylorSamplingProfile_gevrey (hc : 0 < c0) : IsGevreyTwo (taylorSamplingProfile c0) := by
  change IsGevreyTwo (fun q : ℝ × ℝ => (infraredExternalCutoffProfile ((2 / c0) • q) : ℂ))
  simpa only [zero_add] using isGevreyTwo_translate_scale _
    (isGevreyTwo_ofReal infraredExternalCutoffProfile_gevreyTwo)
    (0 : ℝ × ℝ) (2 / c0) (by positivity)

/-- The exact plateau for one step of signed low-mode transport. -/
theorem taylorSamplingProfile_eq_one_on_lowShellModes_succ (hc : 0 < c0) (L : ℝ) (k : ℕ)
    (i : Fin (irDim c0 L)) (hi : i ∈ lowShellModes c0 L (k + 1)) :
    taylorSamplingProfile c0 ((2 : ℝ) ^ k • adaptedMode L ((irEquiv c0 L).symm i).1.1) = 1 := by
  apply taylorSamplingProfile_eq_one c0 hc
  have h := (Finset.mem_filter.mp hi).2
  rw [le_div_iff₀ (by positivity), pow_succ] at h
  rw [planeNorm_smul, abs_of_pos (by positivity), le_div_iff₀ (by norm_num)]
  nlinarith

/-- The planar sampling kernel has a stretched-exponential reserve. -/
theorem taylorSamplingProfile_planar_decay (hc : 0 < c0) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ x : ℝ × ℝ,
      ‖shellInverseFourierInterpolation (taylorSamplingProfile c0) x‖ ≤
        C * Real.exp (-b * Real.sqrt ‖x‖) := by
  obtain ⟨A, b, hA, hb, h⟩ := fourierIntegral_gevreyTwo_decay_of_compact_support
    (taylorSamplingProfile c0) c0 hc.le
    (fun q hq => (norm_le_planeNorm q).trans
      (le_of_lt (lt_of_not_ge fun hq' => hq (taylorSamplingProfile_eq_zero c0 hc hq'))))
    (taylorSamplingProfile_gevrey c0 hc)
  let a : ℝ := (2 * Real.pi)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a ^ 2 * A, b * Real.sqrt a, by positivity, by positivity, fun x => ?_⟩
  have hnorm : ‖(-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))‖ = a * ‖x‖ := by
    have he : (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)) = a • (-x) := by
      apply Prod.ext <;> simp [a, div_eq_inv_mul]
    rw [he, norm_smul, norm_neg, Real.norm_of_nonneg ha.le]
  rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have e : (((2 * Real.pi) ^ 2 : ℝ)⁻¹) = a ^ 2 := (inv_pow (2 * Real.pi) 2).symm
  rw [e, mul_assoc (a ^ 2) A]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  have hh := h (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))
  rw [hnorm, Real.sqrt_mul ha.le] at hh
  simpa only [neg_mul, mul_assoc] using hh

end TiltedIsing.Impl.Reference.GMT20Parameters
