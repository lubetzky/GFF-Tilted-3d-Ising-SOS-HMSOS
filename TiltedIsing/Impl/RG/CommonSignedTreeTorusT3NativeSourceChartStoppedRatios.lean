-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsNativeHistoryBounds
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaPrefix
import Mathlib.Tactic

/-! # Causal normalization on the stopped ordinary prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Weak51

/-- The bulk ratios through the stop obey the uniform quadratic bound
from the quartic entries through that stop. The auxiliary zero extension
is used only in the reference normalization estimate. -/
theorem prescription_stoppedRatios_le_of_localCaps
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r L : ℝ, 0 < S ∧ 0 < r ∧ 0 < L ∧
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.support = support → T.scale.val ≤ S →
    ∀ (J : ℕ) (e : ℝ), 0 < e → e ≤ r →
      (∀ j ≤ J, (T.prescription.localCoefficients j).magnitude ≤ e) →
    ∀ j ≤ J, ‖T.prescription.normalization j - 1‖ ≤ L * e ^ 2 ∧
      ‖T.prescription.normalization j - 1‖ ≤ e := by
  obtain ⟨S, r, L, _, hS, hr, hL, _, hUniform⟩ :=
    physicalPacketFour_nativeHistoryBounds_of_initialTrim support hsupport ⟨1, one_pos⟩
  refine ⟨S, min r ((L + 1)⁻¹), L, hS, lt_min hr (by positivity), hL, ?_⟩
  intro F β x y hb hx w d T hsupportT hScale J e he her hLocal j hj
  subst support
  let l : ℕ → ℝ := fun k => if k ≤ J then T.history.lambda k else 0
  have hPrefix (k : ℕ) (hk : k ≤ J) : T.history.lambda k = l k :=
    (ite_eq_left hk).symm
  have hl (k : ℕ) : |l k| ≤ e := by
    by_cases hk : k ≤ J
    · rw [← hPrefix k hk]
      have hq : ‖(T.prescription.localCoefficients k).quartic‖₊ ≤
          (T.prescription.localCoefficients k).magnitude := le_max_right _ _
      have hqr : ‖(T.history.lambda k : ℂ)‖ ≤ e :=
        (NNReal.coe_le_coe.mpr hq).trans (hLocal k hk)
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hqr
    · simp only [l, ite_eq_right hk, abs_zero]
      exact he.le
  have hReference : |(criticalCausalNormalization (criticalCanonicalNormalizationJet
      T.native l)).z (j + 1)| ≤ L * e ^ 2 := by
    obtain ⟨hRatios, _⟩ := hUniform T.weights T.scale T.parameterCap
      T.packetOne hScale T.weight T.parameter
    exact (hRatios l e he (her.trans (min_le_left _ _)) hl).2 (j + 1)
  have hz := criticalCanonicalNormalization_z_congr_prefix T.native J hPrefix
    (j + 1) (Nat.succ_le_succ hj)
  have hNorm : ‖T.prescription.normalization j - 1‖ ≤ L * e ^ 2 := by
    change ‖1 + (T.normalization.z (j + 1) : ℂ) - 1‖ ≤ _
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact (congrArg abs hz).le.trans hReference
  refine ⟨hNorm, hNorm.trans ?_⟩
  have hLe : e * (L + 1) ≤ 1 := by
    apply (le_div_iff₀ (by positivity : 0 < L + 1)).mp
    simpa only [one_div] using her.trans (min_le_right _ _)
  nlinarith [sq_nonneg e, mul_le_mul_of_nonneg_right hLe he.le]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
