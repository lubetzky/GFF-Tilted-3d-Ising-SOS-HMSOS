-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.JetKernelHistoryPolydiscBounds
import Mathlib.Tactic

/-! # Pure quartic prefix in the same norm as the curvature restart -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- A prescribed quartic history has the exact local-coordinate magnitude
used by the sampled calculus. -/
theorem criticalComplexCurvatureHistory_magnitude (l z : ℕ → ℂ) (j i : ℕ) :
    ((criticalComplexCurvatureHistory l z j).localCoefficients i).magnitude.val = ‖l i‖ := by
  simp [criticalComplexCurvatureHistory, criticalComplexPureHistory, JetLocalCoefficients.magnitude,
    Pi.zero_def]

/-- At fixed calculus constants, the pure quartic prefix starting at zero
has a quadratic irrelevant bound and a linear full-input bound. These
norms are the ones used by the subsequent sampled restart. The final
shell need not be controlled, since it has yet to be integrated. -/
theorem coefficientRgCurvaturePrefix_of_calculusBounds
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (g : ℕ → JetKernelOneStepPairingData D.shell.p)
    (l z : ℕ → ℂ) (k : ℕ) (e : ℝ) (he : 0 ≤ e) (her : e ≤ C.ε₀)
    (hl : ∀ i ≤ k, ‖l i‖ ≤ e) (hz : ∀ i ≤ k, ‖z i‖ ≤ e)
    (hS : ∀ i < k, JetKernelTreeShellControl (g i) C.κ (infraredScale D.shell i) C.c₁ C.cΓ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let H := criticalComplexCurvatureHistory l z k
    let G := jetKernelCanonicalIntegration g
    let I := G.irrelevantFlow D.shell H (JetKernel.zero D.shell.p) k
    let V := G.flowInput D.shell H (JetKernel.zero D.shell.p) k
    let a := C.C₁ * (C.CLoc * e) ^ 2
    I.normAt C.κ C.ρ (infraredScale D.shell k) ≤ ENNReal.ofReal a ∧
      V.normAt C.κ C.ρ (infraredScale D.shell k) ≤ ENNReal.ofReal (C.CLoc * e + a) := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  intro H G I V a
  let s := infraredScale D.shell
  let Z := JetKernel.zero D.shell.p
  have hq : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₁ : 0 ≤ C.C₁ := by
    unfold JetFlowConstants.C₁
    have hCR : 0 ≤ C.cR := zero_le_one.trans bounds.cR_ge_one
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCR) (div_nonneg C.c₁_pos.le C.cΓ_pos.le))
      (sub_nonneg.mpr hq.le)
  have hLoc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have ha : 0 ≤ a := mul_nonneg hC₁ (sq_nonneg _)
  have hzero : Z.trim D.shell 0 = Z :=
    Z.trim_eq_zero_of_onsite_quadratic_zeroJets (fun _ _ _ _ => rfl)
      (fun _ _ _ h => absurd rfl h) D.shell 0
  have hI : (G.irrelevantFlow D.shell H Z k).normAt C.κ C.ρ (s k) ≤ ENNReal.ofReal a := by
    rw [← jetFlowFrom_eq_irrelevantFlowWithSampling, hzero]
    cases k with
    | zero =>
      rw [jetFlowFromWithSampling, JetKernel.zero_normAt]
      exact zero_le
    | succ n =>
      have hζ i (hi : i ≤ n) : ‖H.normalization i - 1‖ ≤ e := by
        have hi' := Nat.lt_succ_of_le hi
        change ‖(if i < n + 1 then 1 + z (i + 1) else 1) - 1‖ ≤ e
        rw [ite_eq_left hi', add_sub_cancel_left]
        exact hz (i + 1) (Nat.succ_le_of_lt hi')
      have hlocal i (hi : i ≤ n) : ((H.localCoefficients i).magnitude : ℝ) ≤ e := by
        change ((criticalComplexCurvatureHistory l z (n + 1)).localCoefficients i).magnitude.val ≤ e
        rw [criticalComplexCurvatureHistory_magnitude]
        exact hl i (Nat.le_succ_of_le hi)
      have hnorm := jetFlowFrom_norm_bound_of_shellControl C g D.shell H Z n e 0 he her le_rfl
        (by positivity [C.cS_pos]) (jetKernelTreeIrrelevantSubmodule D.shell.p).zero_mem
        (by rw [JetKernel.zero_normAt, ENNReal.ofReal_zero])
        (fun i hi => hS i (Nat.lt_succ_of_le hi)) (fun i _ => coefficientRgReferenceSampler_valid D (i + 1))
        (fun i _ => bounds.trim_bound D.shell i (coefficientRgReferenceSampler_valid D (i + 1)) D.shell.p)
        hζ hlocal
        (jetFlowConstants_inputRadius_small C bounds.cR_ge_one).le (n + 1) le_rfl
      simpa only [mul_zero, zero_add] using hnorm
  have hloc : (JetKernel.localize D.shell.p (s k) (H.localCoefficients k)).normAt
        C.κ C.ρ (s k) ≤ ENNReal.ofReal (C.CLoc * e) := by
    have hs : 0 < s k := div_pos D.shell.dStar.property (by positivity)
    apply (JetKernel.localize_normAt_le D.shell.p C.κ C.ρ _ hs _).trans
    apply ENNReal.ofReal_le_ofReal
    change C.CLoc * ((criticalComplexCurvatureHistory l z k).localCoefficients k).magnitude.val ≤ _
    rw [criticalComplexCurvatureHistory_magnitude]
    exact mul_le_mul_of_nonneg_left (hl k le_rfl) hLoc
  have hI' : I.normAt C.κ C.ρ (s k) ≤ ENNReal.ofReal a := by
    unfold I
    rw [← coefficientRgReferenceSampler_flow D G H Z k]
    exact hI
  have hs : 0 < s k := div_pos D.shell.dStar.property (by positivity)
  refine ⟨hI', (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans ?_⟩
  rw [ENNReal.ofReal_add (mul_nonneg hLoc he) ha]
  exact add_le_add hloc hI'

end TiltedIsing.Impl.RG
