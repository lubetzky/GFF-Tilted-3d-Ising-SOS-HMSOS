-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgQuadraticBetaDerivative
public import TiltedIsing.Impl.RG.JetKernelHistoryBetaLocal
import TiltedIsing.Impl.RG.JetKernelHistoryLocalIdentification
import Mathlib.Tactic

/-! # Short memory of quadratic variations of the signed beta -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

variable [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
  (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
  (hread : ∀ K : JetKernel p, K.FiniteAt C.κ C.ρ (infraredScale D j / 2) →
    ENNReal.ofReal ((K.localReadout (infraredScale D j / 2)).magnitude : ℝ) ≤
      ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ (infraredScale D j / 2))

include bounds

set_option backward.isDefEq.respectTransparency false in
/-- The signed finite-history beta derivative in a quadratic direction
obeys a single short-memory bound at all insertion scales. At the last
scale its contracted unary term vanishes before local readout
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgFiniteBeta_fderiv_quadratic_le
    (I : JetKernelTreeFlowSpace p C D 0) (hI : ‖I‖ ≤ 3 * C.cS * C.ε₀)
    (hl : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hz : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀)
    (k : Fin (j + 1)) (M : JetFlowLocalVector) (hM : M.2.2 = 0) :
    let Q := jetKernelTreeFlowNormParameters C D k
    let x := jetKernelHistoryStagePoint C g D H j S hd htrim I k (by omega)
    ‖fderiv ℂ (jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread) (I, 0)
      (jetFlowScaleDirection k (M, 0))‖ ≤
        jetFlowDecay ^ (j - k.val) * C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) *
          ‖jetKernelFlowInputChart p Q x.1‖ * ‖jetKernelLocalInput p Q M‖ := by
  dsimp only
  by_cases hk : k.val = j
  · let a : Fin (j + 1) := ⟨j, by omega⟩
    have ha : k = a := Fin.ext hk
    rw [ha]
    let Q := jetKernelTreeFlowNormParameters C D j
    let x := jetKernelHistoryStagePoint C g D H j S hd htrim I j le_rfl
    let v : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j := jetFlowScaleDirection a (M, 0)
    have hp := jetFlowSelectors_scaleDirection (JetKernelTreeFlowSpace p C D 0) j a a (M, 0)
    simp only [ite_true] at hp
    have hI' : fderiv ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim j (by omega))
        (I, 0) v = 0 := by
      exact (jetKernelHistoryMarkedFirst_bound_of_control C bounds g D H j S hd htrim I
        (jetKernelHistoryJetControl_of_admissible C bounds g D H j S hd htrim I hI hl hz)
        a (M, 0) j (by omega)).1 le_rfl
    have hnorm : ‖H.normalization j + (0 : ℂ) - 1‖ < 1 / 96 := by
      rw [add_zero]
      exact (hz j le_rfl).trans_lt (by linarith [bounds.radius_le])
    have hres : (2 * ‖H.normalization j + (0 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
        4 * (Real.sqrt C.cΓ / Q.ρ) ≤ 1 := by
      have h := jetSharp_normalization_reserve (H.normalization j + 0) hnorm.le
      dsimp [Q, jetKernelTreeFlowNormParameters]
      linarith [C.gram_reserve]
    have hsmall : (C.c₁ / C.cΓ) * ‖jetKernelFlowInputChart p Q x.1‖ < 1 :=
      (mul_le_mul_of_nonneg_left
        (jetKernelHistoryStagePoint_input_norm_le C bounds g D H j S hd htrim I hI hl hz j le_rfl)
        (div_pos C.c₁_pos C.cΓ_pos).le).trans_lt
        (jetFlowConstants_inputRadius_small C bounds.cR_ge_one)
    rw [jetKernelFiniteHistoryBetaMap_fderiv_step C bounds g D H j S hd htrim hread I hI hl hz]
    change ‖fderiv ℂ _ _ ((_, jetFlowLocalSelector _ j a v), jetFlowNormalizationSelector _ j a v)‖ ≤ _
    rw [hI', show jetFlowLocalSelector _ j a v = M from congrArg Prod.fst hp,
      show jetFlowNormalizationSelector _ j a v = 0 from congrArg Prod.snd hp]
    have hb := (S j le_rfl).jointHistoryBeta_fderiv_quadratic_norm_le Q C.κ_pos
      (jetFlowConstants_normalization_one_reserve C) C.CL C.CL_pos.le hread
      (H.normalization j) 0 hnorm hres x.1.1 x.1.2 hsmall M hM
    change ‖fderiv ℂ _ x ((0, M), 0)‖ ≤
      jetFlowDecay ^ (j - j) * C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) *
        ‖jetKernelFlowInputChart p Q x.1‖ * ‖jetKernelLocalInput p Q M‖
    have hx : (x.1, (0 : ℂ)) = x := rfl
    simpa only [Nat.sub_self, pow_zero, one_mul, mul_assoc, hx,
      show Q.ρ = C.ρ from rfl, show (x.1.1, x.1.2) = x.1 from Prod.mk.eta] using hb
  · simpa only [ite_eq_right hk, add_zero] using
      jetKernelFiniteHistoryBetaMap_fderiv_local_bound C bounds g D H j S hd htrim hread I hI hl hz k M

omit hread in
set_option backward.isDefEq.respectTransparency false in
/-- With zero initial irrelevant kernel, the full input radius in
the one-mark derivative is proportional to the actual small history
amplitude, uniformly in the prefix (Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgHistoryInput_norm_le_of_zeroInitial
    {e : ℝ} (he : 0 ≤ e) (heC : e ≤ C.ε₀)
    (hl : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ e)
    (hz : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ e) (k : ℕ) (hk : k ≤ j) :
    let Q := jetKernelTreeFlowNormParameters C D k
    let x := jetKernelHistoryStagePoint C g D H j S hd htrim
      (0 : JetKernelTreeFlowSpace p C D 0) k hk
    ‖jetKernelFlowInputChart p Q x.1‖ ≤ (C.CLoc + C.C₁ * C.CLoc ^ 2 * C.ε₀) * e := by
  intro Q x
  let I : JetKernelTreeFlowSpace p C D 0 := 0
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hR : 0 ≤ C.cR := (by norm_num : (0 : ℝ) ≤ 1).trans bounds.cR_ge_one
  have hC₁ : 0 ≤ C.C₁ := by
    have hq : jetFlowDecay < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    unfold JetFlowConstants.C₁
    positivity [C.c₁_pos, C.cΓ_pos, sub_pos.mpr hq]
  have hI : ‖I‖ ≤ 3 * C.cS * C.ε₀ := by
    change ‖(0 : JetKernelTreeFlowSpace p C D 0)‖ ≤ _
    rw [norm_zero]
    positivity [C.cS_pos, C.epsilon_pos]
  have hsmall := jetFlowConstants_inputRadius_small C bounds.cR_ge_one
  have hctl := jetKernelFiniteHistoryMap_admissible_point C bounds g D H j S hd htrim
    I hI (fun h hh => (hl h hh).trans heC) (fun h hh => (hz h hh).trans heC)
  have hflow := jetFlowFrom_norm_bound_of_shellControl C g D H I.val j e 0 he heC le_rfl
    (by positivity [C.cS_pos]) I.property.1 (by
      change (JetKernel.zero p).normAt _ _ _ ≤ _
      rw [JetKernel.zero_normAt]; exact bot_le) S hd htrim hz hl hsmall.le k (by omega)
  have heq : (jetKernelFlowInputChart p Q x.1).val =
      (JetKernel.localize p (infraredScale D k) (H.localCoefficients k)).add
        (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I.val k) := by
    change (jetKernelFlowInputChart p Q
      (jetKernelFiniteHistoryMap C g D H j S hd htrim k (by omega) (I, 0),
        jetFlowLocalEncode (H.localCoefficients k))).val = _
    rw [jetKernelFlowInputChart_kernel, (hctl.2 k (by omega)).1]
    apply JetKernel.ext_value
    funext n a y
    exact add_comm _ _
  have hscale : 0 < infraredScale D k := div_pos D.dStar.property (by positivity)
  have hloc := (JetKernel.localize_normAt_le p C.κ C.ρ _ hscale (H.localCoefficients k)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hl k hk) hL))
  simp only [mul_zero, zero_add] at hflow
  have h : (jetKernelFlowInputChart p Q x.1).val.normAt Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal (C.CLoc * e + C.C₁ * (C.CLoc * e) ^ 2) := by
    change (jetKernelFlowInputChart p Q x.1).val.normAt C.κ C.ρ (infraredScale D k) ≤ _
    rw [heq, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (JetKernel.add_normAt_le _ _ _ _ _ hscale.le).trans (add_le_add hloc hflow)
  rw [jetKernelFiniteInputSpace_norm_eq Q] at h
  have hsq := mul_nonneg (mul_nonneg hC₁ (sq_nonneg C.CLoc))
    (mul_nonneg he (sub_nonneg.mpr heC))
  have hbound : 0 ≤ (C.CLoc + C.C₁ * C.CLoc ^ 2 * C.ε₀) * e :=
    mul_nonneg (add_nonneg hL (mul_nonneg (mul_nonneg hC₁ (sq_nonneg C.CLoc)) C.epsilon_pos.le)) he
  exact (ENNReal.ofReal_le_ofReal_iff hbound).mp
    (h.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hsq])))

end TiltedIsing.Impl.RG
