-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarSuffixMark
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceSuffixReadoutBound
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceTerminalMarks
import Mathlib.Tactic

/-! # Earlier scalar derivatives of the prescribed reference readouts

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. Read the exact signed contracted tangent after the
two affected operations, then differentiate the terminal scalar
normalization in the prescribed quartic beta.
-/

public section

namespace TiltedIsing.Impl.RG

open Filter Metric
open scoped Topology

private theorem referenceBeta_derivativeNorm_le
    {Q J Q' J' : ℂ} (hJ : ‖J‖ ≤ 1 / 2) :
    ‖Q' / (1 + J) ^ 2 - 2 * Q * J' / (1 + J) ^ 3‖ ≤
      4 * ‖Q'‖ + 16 * ‖Q‖ * ‖J'‖ := by
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + J‖ := by
    have h := norm_sub_le ((1 : ℂ) + J) J
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_pow]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hden 2)).trans_eq (by ring)
  · rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_two]
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hden 3)).trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- An earlier scalar-coordinate derivative of the actual prescribed
scalar and normalized beta has the quadratic activity factor and the
geometric decay over the suffix. The constants and activity radius
are fixed before the adapted chart and the choice of shells. -/
theorem coefficientRgReferenceEarlier_marks_le_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e₀ A : ℝ, 0 < e₀ ∧ 0 < A ∧
      ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (k n : ℕ) (e : ℝ),
        0 ≤ e → e ≤ e₀ → m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ h ≤ k + 2 + n, ‖l h‖ ≤ e) →
        (∀ h ≤ k + 2 + n + 1, h ≠ k + 1 → ‖z h‖ ≤ C.ε₀) →
        (∀ u : ℂ, ‖u‖ < 1 / 96 → ∀ h ≤ k + 2 + n,
          Nonempty (JetKernelTreeShellControl
            (sourceRGShellPairing D (criticalComplexShells D (Function.update z (k + 1) u) true h))
            C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) →
        ∀ t : ℂ, ‖t‖ ≤ 1 / 192 →
          let scalar (u : ℂ) := criticalComplexPrescribedScalar D l (Function.update z (k + 1) u) (k + 2 + n)
          let beta (u : ℂ) := criticalComplexPrescribedReferenceBeta D l (Function.update z (k + 1) u) (k + 2 + n)
          ∃ dS dB : ℂ, HasDerivAt scalar dS t ∧ HasDerivAt beta dB t ∧
            ‖dS‖ ≤ A * jetFlowDecay ^ n * e ^ 2 ∧ ‖dB‖ ≤ A * jetFlowDecay ^ n * e ^ 2 := by
  obtain ⟨r, _, hr, _, hbeta⟩ := coefficientRgPrescribedReferenceBeta_le_of_shellControl C bounds hm
  obtain ⟨KQ, hKQ, hread⟩ := coefficientRgPrescribedReferenceReadouts_le_of_shellControl C bounds
  let T := C.C₁ * C.CLoc ^ 2
  let r₁ := 3 * C.cS * C.ε₀ / (1 + |T|)
  have hr₁ : 0 < r₁ := by positivity [C.cS_pos, C.epsilon_pos]
  let M := 1 + |384 * C.calculusMemoryConstant * T|
  let A := max (2 / m) (16 + 16 * (1 + KQ) * (2 / m)) * M
  have hM : 0 < M := by dsimp [M]; positivity
  have hA : 0 < A := mul_pos ((div_pos (by norm_num) hm).trans_le (le_max_left _ _)) hM
  refine ⟨min (min r C.ε₀) r₁, A, lt_min (lt_min hr C.epsilon_pos) hr₁, hA, ?_⟩
  intro D l z k n e he he₀ hmD hl hz hS t ht scalar beta
  let j := k + 2 + n
  let z' (u : ℂ) := Function.update z (k + 1) u
  let ζ := 1 + z (j + 1)
  let Q (u : ℂ) := criticalComplexPrescribedQuartic D l (z' u) j
  let L := linearDispersion D.shell 0 (jetMomentumBasis 0)
  have hε := (he₀.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrad := @JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds
  have he₁ : e ≤ 1 := hε.trans (hrad.trans (by norm_num))
  have hseed : C.C₁ * (C.CLoc * e) ^ 2 ≤ 3 * C.cS * C.ε₀ := by
    have hp : 0 < 1 + |T| := by positivity
    have hb := (le_div_iff₀ hp).mp (he₀.trans (min_le_right _ _))
    calc
      _ = T * e ^ 2 := by dsimp [T]; ring
      _ ≤ (1 + |T|) * e ^ 2 := mul_le_mul_of_nonneg_right (by linarith [le_abs_self T]) (sq_nonneg _)
      _ ≤ e * (1 + |T|) := by
        rw [mul_comm e]
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg he (sub_nonneg.mpr he₁)]) hp.le
      _ ≤ _ := hb
  have hT (h : ℕ) (hh : h ≤ n) : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true (k + 2 + h)))
      C.κ (infraredScale D.shell (k + 2 + h)) C.c₁ C.cΓ) := by
    have hs : criticalComplexShells D (z' 0) true (k + 2 + h) =
        criticalComplexShells D z true (k + 2 + h) := by
      funext w q
      rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
      rw [show z' 0 (k + 2 + h) = z (k + 2 + h) from Function.update_of_ne (by omega) _ _]
    rw [← hs]
    exact hS 0 (by norm_num) _ (by omega)
  obtain ⟨v, hv, hnorm⟩ := coefficientRgReferenceScalarSuffixMark_hasDerivAt_of_shellControl
    C bounds D l z k n e he hε hl hz hseed (fun u hu h hh => hS u hu h (by omega)) hT t ht
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let G (u : ℂ) := sourceRGIntegration D (criticalComplexShells D (z' u) true)
  let H (u : ℂ) : JetKernelPrescribedHistory := ⟨fun h => ⟨0, 0, l h⟩, fun h => 1 + z' u (h + 1)⟩
  let b (u : ℂ) := jetFlowLocalEncode (((G u).betaKernel j ((H u).normalization j)
    ((G u).flowInput D.shell (H u) (JetKernel.zero D.shell.p) j)).localReadout (infraredScale D.shell (j + 1)))
  have hb : HasDerivAt b v t := hv
  have ht' : t ∈ ball (0 : ℂ) (1 / 96) := mem_ball_zero_iff.mpr (ht.trans_lt (by norm_num))
  have hz' (u : ℂ) (hu : ‖u‖ < 1 / 96) (h : ℕ) (hh : h ≤ j + 1) : ‖z' u h‖ ≤ 1 / 96 := by
    by_cases h' : h = k + 1
    · subst h
      simpa only [z', Function.update_self] using hu.le
    · simpa only [z', Function.update_of_ne h'] using ((hz h hh h').trans hrad).trans (by norm_num : (1 / 192 : ℝ) ≤ 1 / 96)
  have heq (u : ℂ) (hu : ‖u‖ < 1 / 96) :
      scalar u = ζ * (b u).2.1 0 0 / L ∧ Q u - l j = ζ ^ 2 * (b u).2.2 := by
    have hh := coefficientRgReferenceFlowBeta_readouts_eq_of_shellControl C bounds D l (z' u) j e he hε hl
      (hz' u hu) (hS u hu)
    have hζ : (H u).normalization j = ζ := by
      change 1 + z' u (j + 1) = 1 + z (j + 1)
      rw [show z' u (j + 1) = z (j + 1) from Function.update_of_ne (by dsimp [j]; omega) _ _]
    change scalar u = (H u).normalization j * (b u).2.1 0 0 / L ∧
      Q u - l j = ((H u).normalization j) ^ 2 * (b u).2.2 at hh
    rwa [hζ] at hh
  let row : (Fin 2 → Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.proj (0 : Fin 2)
  let cell : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 2)
  let LS : JetFlowLocalVector →L[ℂ] ℂ :=
    cell.comp (row.comp ((ContinuousLinearMap.fst ℂ _ ℂ).comp
      (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) _)))
  let LQ : JetFlowLocalVector →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ (Fin 2 → Fin 2 → ℂ) ℂ).comp
      (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) _)
  let dS := ζ * v.2.1 0 0 / L
  let dQ := ζ ^ 2 * v.2.2
  have hDS : HasDerivAt scalar dS t := by
    have hh := LS.hasFDerivAt.comp_hasDerivAt t hb
    exact ((hh.const_mul ζ).div_const L).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht') (fun u hu => (heq u (mem_ball_zero_iff.mp hu)).1))
  have hDQ : HasDerivAt (fun u => Q u - l j) dQ t := by
    have hh := LQ.hasFDerivAt.comp_hasDerivAt t hb
    exact (hh.const_mul (ζ ^ 2)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht') (fun u hu => (heq u (mem_ball_zero_iff.mp hu)).2))
  have hzt := hz' t (mem_ball_zero_iff.mp ht')
  obtain ⟨⟨_, hscalar⟩, _⟩ := hbeta D l (z' t) j e he
    ((he₀.trans (min_le_left _ _)).trans (min_le_left _ _)) hmD hl
    (fun h hh => hzt h (by omega)) (hS t (mem_ball_zero_iff.mp ht'))
  have hnonzero : (1 : ℂ) + scalar t ≠ 0 := by
    intro h
    have hs := norm_sub_le ((1 : ℂ) + scalar t) (scalar t)
    rw [add_sub_cancel_right, norm_one, h, norm_zero, zero_add] at hs
    linarith
  let dB := dQ / (1 + scalar t) ^ 2 - 2 * Q t * dS / (1 + scalar t) ^ 3
  have hDB : HasDerivAt beta dB t := by
    have hh := criticalComplexPrescribedReferenceBeta_hasDerivAt_of_generated D (fun _ => l) z' j
      t dQ dS 0 hDQ hDS (hasDerivAt_const _ _) hnonzero
    simpa only [dB, mul_zero, sub_zero] using hh
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hweight : 0 ≤ jetFlowDecay ^ n * e ^ 2 := by positivity
  have hvM : ‖v‖ ≤ M * (jetFlowDecay ^ n * e ^ 2) := by
    refine hnorm.trans ?_
    rw [show C.calculusMemoryConstant * jetFlowDecay ^ n * (384 * (C.C₁ * (C.CLoc * e) ^ 2)) =
      (384 * C.calculusMemoryConstant * T) * (jetFlowDecay ^ n * e ^ 2) by dsimp [T]; ring]
    exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [le_abs_self (384 * C.calculusMemoryConstant * T)]) hweight
  let B := M * (jetFlowDecay ^ n * e ^ 2)
  have hB : 0 ≤ B := mul_nonneg hM.le hweight
  have hnormζ : ‖ζ‖ ≤ 2 := by
    have hn := norm_add_le (1 : ℂ) (z (j + 1))
    rw [norm_one] at hn
    have hzj := hz (j + 1) le_rfl (by dsimp [j]; omega)
    linarith [hzj.trans hrad]
  have hDSnorm : ‖dS‖ ≤ (2 / m) * B := by
    have hp : ‖v.2.1 0 0‖ ≤ ‖v‖ :=
      (norm_le_pi_norm (v.2.1 0) 0).trans ((norm_le_pi_norm v.2.1 0).trans
        ((norm_fst_le v.2).trans (norm_snd_le v)))
    change ‖ζ * v.2.1 0 0 / L‖ ≤ _
    rw [norm_div, norm_mul]
    calc
      _ ≤ (2 * B) / ‖L‖ := div_le_div_of_nonneg_right
        (mul_le_mul hnormζ (hp.trans hvM) (norm_nonneg _) (by norm_num)) (norm_nonneg _)
      _ ≤ (2 * B) / m := div_le_div_of_nonneg_left (by positivity) hm hmD
      _ = _ := by ring
  have hDQnorm : ‖dQ‖ ≤ 4 * B := by
    change ‖ζ ^ 2 * v.2.2‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hnormζ 2).trans_eq (by norm_num))
      ((norm_snd_le v.2).trans ((norm_snd_le v).trans hvM)) (norm_nonneg _) (by norm_num)
  obtain ⟨_, hQ⟩ := hread D l (z' t) j e he hε hl
    (fun h hh => hzt h (by omega)) (hS t (mem_ball_zero_iff.mp ht'))
  have hQnorm : ‖Q t‖ ≤ 1 + KQ := by
    have h := norm_add_le (Q t - l j) (l j)
    rw [sub_add_cancel] at h
    have hsq : e ^ 2 ≤ 1 := (pow_le_pow_left₀ he he₁ 2).trans_eq (by norm_num)
    have hgen : ‖Q t - l j‖ ≤ KQ :=
      hQ.trans ((mul_le_mul_of_nonneg_left hsq hKQ.le).trans_eq (mul_one _))
    exact h.trans ((add_le_add hgen ((hl j le_rfl).trans he₁)).trans_eq (add_comm _ _))
  have hDBnorm : ‖dB‖ ≤ (16 + 16 * (1 + KQ) * (2 / m)) * B := by
    refine (referenceBeta_derivativeNorm_le hscalar).trans ?_
    calc
      _ ≤ 4 * (4 * B) + (16 * (1 + KQ)) * ((2 / m) * B) :=
        add_le_add (mul_le_mul_of_nonneg_left hDQnorm (by norm_num))
          (mul_le_mul (mul_le_mul_of_nonneg_left hQnorm (by norm_num)) hDSnorm (norm_nonneg _) (by positivity))
      _ = _ := by ring
  refine ⟨dS, dB, hDS, hDB, hDSnorm.trans ?_, hDBnorm.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hB).trans_eq (by dsimp [B, A]; ring)
  · exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hB).trans_eq (by dsimp [B, A]; ring)

end TiltedIsing.Impl.RG
