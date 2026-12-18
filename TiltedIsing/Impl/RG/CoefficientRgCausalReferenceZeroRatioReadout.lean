-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceZeroRatioSuffix
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceTerminalMarks
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceSuffixReadoutBound
import Mathlib.Tactic

/-! # Quadratic short memory of the prescribed shell-zero ratio -/

public section

namespace TiltedIsing.Impl.RG

open Filter Metric

set_option backward.isDefEq.respectTransparency false in
/-- The shell-zero scalar mark of either actual prescribed readout
is quadratic, with geometric memory at every nonterminal prefix. -/
theorem coefficientRgReferenceZeroRatio_marks_le_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e₀ A : ℝ, 0 < e₀ ∧ 0 < A ∧
      ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (n : ℕ) (e : ℝ),
        0 ≤ e → e ≤ e₀ → m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ h ≤ 1 + n, ‖l h‖ ≤ e) →
        (∀ h ≤ 1 + n + 1, h ≠ 0 → ‖z h‖ ≤ C.ε₀) →
        (∀ u : ℂ, ‖u‖ < 1 / 96 → ∀ h ≤ 1 + n, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (Function.update z 0 u) true h))
          C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) →
        ∀ t : ℂ, ‖t‖ ≤ 1 / 192 →
          let scalar (u : ℂ) := criticalComplexPrescribedScalar D l (Function.update z 0 u) (1 + n)
          let beta (u : ℂ) := criticalComplexPrescribedReferenceBeta D l (Function.update z 0 u) (1 + n)
          ∃ dS dB : ℂ, HasDerivAt scalar dS t ∧ HasDerivAt beta dB t ∧
            ‖dS‖ ≤ A * jetFlowDecay ^ n * e ^ 2 ∧ ‖dB‖ ≤ A * jetFlowDecay ^ n * e ^ 2 := by
  obtain ⟨r, _, hr, _, hscalar⟩ := coefficientRgPrescribedReferenceBeta_le_of_shellControl C bounds hm
  obtain ⟨K, hK, hread⟩ := coefficientRgPrescribedReferenceReadouts_le_of_shellControl C bounds
  let T := C.C₁ * C.CLoc ^ 2
  let r₁ := 3 * C.cS * C.ε₀ / (1 + |T|)
  have hr₁ : 0 < r₁ := by positivity [C.cS_pos, C.epsilon_pos]
  let A₀ := 1 + |384 * C.calculusMemoryConstant * T|
  let A := (16 + (1 + 16 * (1 + K)) * (2 / m)) * A₀
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨min (min r C.ε₀) r₁, A, lt_min (lt_min hr C.epsilon_pos) hr₁, hA, ?_⟩
  intro D l z n e he he₀ hlin hl hz hS t ht scalar beta
  let j := 1 + n
  let z' (u : ℂ) := Function.update z 0 u
  let ζ := 1 + z (j + 1)
  let L := linearDispersion D.shell 0 (jetMomentumBasis 0)
  let Q (u : ℂ) := criticalComplexPrescribedQuartic D l (z' u) j
  have heC := (he₀.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrad := @JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds
  have he₁ : e ≤ 1 := heC.trans (hrad.trans (by norm_num))
  have hseed : C.C₁ * (C.CLoc * e) ^ 2 ≤ 3 * C.cS * C.ε₀ := by
    have hh := (le_div_iff₀ (by positivity : 0 < 1 + |T|)).mp (he₀.trans (min_le_right _ _))
    calc
      _ = T * e ^ 2 := by dsimp [T]; ring
      _ ≤ (1 + |T|) * e ^ 2 := mul_le_mul_of_nonneg_right (by linarith [le_abs_self T]) (sq_nonneg _)
      _ ≤ e * (1 + |T|) := by
        rw [mul_comm e]
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg he (sub_nonneg.mpr he₁)]) (by positivity)
      _ ≤ _ := hh
  have hT (h : ℕ) (hh : h ≤ n) :
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D z true (1 + h)))
        C.κ (infraredScale D.shell (1 + h)) C.c₁ C.cΓ) := by
    have heq : criticalComplexShells D (z' 0) true (1 + h) = criticalComplexShells D z true (1 + h) := by
      funext w q
      rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
      rw [show z' 0 (1 + h) = z (1 + h) from Function.update_of_ne (by omega) _ _]
    rw [← heq]
    exact hS 0 (by norm_num) _ (by omega)
  obtain ⟨v, hv, hvb⟩ := coefficientRgReferenceZeroRatioSuffix_hasDerivAt_of_shellControl C bounds
    D l z n e he heC hl hz hseed (fun u hu => hS u hu 0 (by omega)) hT t ht
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let G (u : ℂ) := sourceRGIntegration D (criticalComplexShells D (z' u) true)
  let P : JetKernelPrescribedHistory := ⟨fun h => ⟨0, 0, l h⟩, fun h => 1 + z (h + 1)⟩
  let B (u : ℂ) := jetFlowLocalEncode (((G u).betaKernel j (P.normalization j)
    ((G u).flowInput D.shell P (JetKernel.zero D.shell.p) j)).localReadout (infraredScale D.shell (j + 1)))
  have hB : HasDerivAt B v t := hv
  have ht' : t ∈ ball (0 : ℂ) (1 / 96) := mem_ball_zero_iff.mpr (ht.trans_lt (by norm_num))
  have hz₁ (u : ℂ) (hu : ‖u‖ < 1 / 96) (h : ℕ) (hh : h ≤ j + 1) : ‖z' u h‖ ≤ 1 / 96 := by
    by_cases heq : h = 0
    · subst h
      simpa only [z', Function.update_self] using hu.le
    · simpa only [z', Function.update_of_ne heq] using ((hz h hh heq).trans hrad).trans (by norm_num : (1 / 192 : ℝ) ≤ 1 / 96)
  have hP (u : ℂ) : (⟨fun h => ⟨0, 0, l h⟩, fun h => 1 + z' u (h + 1)⟩ :
      JetKernelPrescribedHistory) = P := by
    congr 1
  have heq (u : ℂ) (hu : u ∈ ball (0 : ℂ) (1 / 96)) :
      scalar u = ζ * (B u).2.1 0 0 / L ∧ Q u - l j = ζ ^ 2 * (B u).2.2 := by
    have hu' := mem_ball_zero_iff.mp hu
    have hr := coefficientRgReferenceFlowBeta_readouts_eq_of_shellControl C bounds D l (z' u) j e he heC hl
      (hz₁ u hu') (hS u hu')
    simp only [hP] at hr
    exact hr
  let row : (Fin 2 → Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.proj (0 : Fin 2)
  let cell : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 2)
  let tail : JetFlowLocalVector →L[ℂ] ((Fin 2 → Fin 2 → ℂ) × ℂ) :=
    ContinuousLinearMap.snd ℂ _ _
  let LS := cell.comp (row.comp ((ContinuousLinearMap.fst ℂ _ ℂ).comp tail))
  let LQ := (ContinuousLinearMap.snd ℂ _ ℂ).comp tail
  let dS := ζ * v.2.1 0 0 / L
  let dQ := ζ ^ 2 * v.2.2
  have hdS : HasDerivAt scalar dS t :=
    (((LS.hasFDerivAt.comp_hasDerivAt t hB).const_mul ζ).div_const L).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht') (fun u hu => (heq u hu).1))
  have hdQ : HasDerivAt (fun u => Q u - l j) dQ t :=
    ((LQ.hasFDerivAt.comp_hasDerivAt t hB).const_mul (ζ ^ 2)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht') (fun u hu => (heq u hu).2))
  have Ht := mem_ball_zero_iff.mp ht'
  have hzs := hz₁ t Ht
  obtain ⟨⟨_, hs⟩, _⟩ := hscalar D l (z' t) j e he
    ((he₀.trans (min_le_left _ _)).trans (min_le_left _ _)) hlin hl
    (fun h hh => hzs h (by omega)) (hS t Ht)
  have hden : (1 / 2 : ℝ) ≤ ‖1 + scalar t‖ := by
    have hh := norm_sub_le ((1 : ℂ) + scalar t) (scalar t)
    rw [add_sub_cancel_right, norm_one] at hh
    change ‖scalar t‖ ≤ 1 / 2 at hs
    linarith
  let dB := dQ / (1 + scalar t) ^ 2 - 2 * Q t * dS / (1 + scalar t) ^ 3
  have hdB : HasDerivAt beta dB t := by
    have hh := criticalComplexPrescribedReferenceBeta_hasDerivAt_of_generated D (fun _ => l) z' j
      t dQ dS 0 hdQ hdS (hasDerivAt_const _ _) (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hden))
    simpa only [dB, mul_zero, sub_zero] using hh
  have hdec : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  let w := jetFlowDecay ^ n * e ^ 2
  have hw : 0 ≤ w := by positivity
  have hv' : ‖v‖ ≤ A₀ * w := by
    apply hvb.trans
    rw [show C.calculusMemoryConstant * jetFlowDecay ^ n * (384 * (C.C₁ * (C.CLoc * e) ^ 2)) =
      (384 * C.calculusMemoryConstant * T) * w by dsimp [T, w]; ring]
    exact mul_le_mul_of_nonneg_right (by dsimp [A₀]; linarith [le_abs_self (384 * C.calculusMemoryConstant * T)]) hw
  have hζ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (z (j + 1))
    rw [norm_one] at hh
    have hj := (hz (j + 1) le_rfl (Nat.succ_ne_zero j)).trans hrad
    dsimp only [ζ]
    linarith
  have hSn : ‖dS‖ ≤ (2 / m) * (A₀ * w) := by
    have hp : ‖v.2.1 0 0‖ ≤ ‖v‖ :=
      (norm_le_pi_norm (v.2.1 0) 0).trans ((norm_le_pi_norm v.2.1 0).trans
        ((norm_fst_le v.2).trans (norm_snd_le v)))
    simp only [dS, norm_div, norm_mul]
    calc
      _ ≤ (2 * (A₀ * w)) / ‖L‖ := div_le_div_of_nonneg_right
        (mul_le_mul hζ (hp.trans hv') (norm_nonneg _) (by norm_num)) (norm_nonneg _)
      _ ≤ (2 * (A₀ * w)) / m := div_le_div_of_nonneg_left (by positivity) hm hlin
      _ = _ := by ring
  have hQn : ‖dQ‖ ≤ 4 * (A₀ * w) := by
    simp only [dQ, norm_mul, norm_pow]
    exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hζ 2).trans_eq (by norm_num))
      ((norm_snd_le v.2).trans ((norm_snd_le v).trans hv')) (norm_nonneg _) (by norm_num)
  obtain ⟨_, hq⟩ := hread D l (z' t) j e he heC hl (fun h hh => hzs h (by omega)) (hS t Ht)
  have hQt : ‖Q t‖ ≤ 1 + K := by
    have hh := norm_add_le (Q t - l j) (l j)
    rw [sub_add_cancel] at hh
    have hsq : e ^ 2 ≤ 1 := (pow_le_pow_left₀ he he₁ 2).trans_eq (by norm_num)
    exact hh.trans ((add_le_add
      (hq.trans ((mul_le_mul_of_nonneg_left hsq hK.le).trans_eq (mul_one _)))
      ((hl j le_rfl).trans he₁)).trans_eq (add_comm _ _))
  have hb : ‖dB‖ ≤ 4 * ‖dQ‖ + 16 * ‖Q t‖ * ‖dS‖ := by
    apply (norm_sub_le _ _).trans
    simp only [norm_div, norm_pow, norm_mul, Complex.norm_two]
    apply add_le_add
    · exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hden 2)).trans_eq (by ring)
    · exact (div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hden 3)).trans_eq (by ring)
  have hBfinal : ‖dB‖ ≤ (16 + 16 * (1 + K) * (2 / m)) * (A₀ * w) := by
    exact (hb.trans (add_le_add (mul_le_mul_of_nonneg_left hQn (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_left hQt (by norm_num)) hSn (norm_nonneg _) (by positivity)))).trans_eq (by ring)
  have hleS : 2 / m ≤ 16 + (1 + 16 * (1 + K)) * (2 / m) := by
    nlinarith [mul_nonneg (show 0 ≤ 16 * (1 + K) by positivity) (div_pos (by norm_num : (0 : ℝ) < 2) hm).le]
  have hleB : 16 + 16 * (1 + K) * (2 / m) ≤ 16 + (1 + 16 * (1 + K)) * (2 / m) := by
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hm]
  refine ⟨dS, dB, hdS, hdB, hSn.trans ?_, hBfinal.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_right hleS (by positivity)).trans_eq (by dsimp [A, w]; ring)
  · exact (mul_le_mul_of_nonneg_right hleB (by positivity)).trans_eq (by dsimp [A, w]; ring)

end TiltedIsing.Impl.RG
