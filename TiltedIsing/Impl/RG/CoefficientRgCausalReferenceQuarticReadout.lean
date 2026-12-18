-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceQuarticSuffix
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceSuffixReadoutBound
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceTerminalMarks
import Mathlib.Tactic

/-! # Nonterminal quartic marks of the prescribed reference readouts

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. The contracted tangent gives the scalar and generated
quartic tangents by the signed readout identities. The outgoing
normalization is then differentiated on the same prescribed history.
-/

public section

namespace TiltedIsing.Impl.RG

open Filter Metric
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
/-- A quartic mark at shell `k` in the actual prescribed scalar
and normalized beta at shell `k + 1 + n` is bounded by
`A * jetFlowDecay ^ n * e`. The common activity radius and constant
precede the chart, history and choice of shells. -/
theorem coefficientRgReferenceNonterminalQuartic_marks_le_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e₀ A : ℝ, 0 < e₀ ∧ 0 < A ∧
      ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (k n : ℕ) (e : ℝ),
        0 < e → e ≤ e₀ → m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ h ≤ k + 1 + n, h ≠ k → ‖l h‖ ≤ e) →
        (∀ h ≤ k + 1 + n + 1, ‖z h‖ ≤ C.ε₀) →
        (∀ h ≤ k + 1 + n, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D z true h))
          C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) →
        ∀ t : ℂ, ‖t‖ ≤ e →
          let scalar (u : ℂ) := criticalComplexPrescribedScalar D (Function.update l k u) z (k + 1 + n)
          let beta (u : ℂ) := criticalComplexPrescribedReferenceBeta D (Function.update l k u) z (k + 1 + n)
          ∃ dS dB : ℂ, HasDerivAt scalar dS t ∧ HasDerivAt beta dB t ∧
            ‖dS‖ ≤ A * jetFlowDecay ^ n * e ∧ ‖dB‖ ≤ A * jetFlowDecay ^ n * e := by
  obtain ⟨r, _, hr, _, hbeta⟩ := coefficientRgPrescribedReferenceBeta_le_of_shellControl C bounds hm
  obtain ⟨K, hK, hread⟩ := coefficientRgPrescribedReferenceReadouts_le_of_shellControl C bounds
  let T := C.C₁ * C.CLoc ^ 2
  let r₁ := 3 * C.cS * C.ε₀ / (1 + |4 * T|)
  have hr₁ : 0 < r₁ := by positivity [C.cS_pos, C.epsilon_pos]
  let M := 1 + |8 * C.calculusMemoryConstant * T|
  let A := max (2 / m) (16 + 16 * (1 + K) * (2 / m)) * M
  have hM : 0 < M := by dsimp [M]; positivity
  have hA : 0 < A := mul_pos ((div_pos (by norm_num) hm).trans_le (le_max_left _ _)) hM
  refine ⟨min (min r (C.ε₀ / 2)) r₁, A, lt_min (lt_min hr (half_pos C.epsilon_pos)) hr₁, hA, ?_⟩
  intro D l z k n e he he₀ hmD hl hz hS t ht scalar beta
  let j := k + 1 + n
  let l' (u : ℂ) := Function.update l k u
  let ζ := 1 + z (j + 1)
  let Q (u : ℂ) := criticalComplexPrescribedQuartic D (l' u) z j
  let L := linearDispersion D.shell 0 (jetMomentumBasis 0)
  have hε : 2 * e ≤ C.ε₀ := by
    linarith [(he₀.trans (min_le_left _ _)).trans (min_le_right r (C.ε₀ / 2))]
  have hrad := @JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds
  have he₁ : e ≤ 1 := by linarith
  have hseed : C.C₁ * (C.CLoc * (2 * e)) ^ 2 ≤ 3 * C.cS * C.ε₀ := by
    have hp : 0 < 1 + |4 * T| := by positivity
    have hb := (le_div_iff₀ hp).mp (he₀.trans (min_le_right _ _))
    calc
      _ = (4 * T) * e ^ 2 := by dsimp [T]; ring
      _ ≤ (1 + |4 * T|) * e ^ 2 := mul_le_mul_of_nonneg_right (by linarith [le_abs_self (4 * T)]) (sq_nonneg _)
      _ ≤ e * (1 + |4 * T|) := by
        rw [mul_comm e]
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]) hp.le
      _ ≤ _ := hb
  obtain ⟨v, hv, hnorm⟩ := coefficientRgReferenceQuarticSuffix_hasDerivAt_of_shellControl
    C bounds D l z k n e he hε hl hz hseed hS t ht
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let G := sourceRGIntegration D (criticalComplexShells D z true)
  let H (u : ℂ) : JetKernelPrescribedHistory := ⟨fun h => ⟨0, 0, l' u h⟩, fun h => 1 + z (h + 1)⟩
  let b (u : ℂ) := jetFlowLocalEncode ((G.betaKernel j ζ
    (G.flowInput D.shell (H u) (JetKernel.zero D.shell.p) j)).localReadout (infraredScale D.shell (j + 1)))
  have hb : HasDerivAt b v t := hv
  have ht' : t ∈ ball (0 : ℂ) (2 * e) := mem_ball_zero_iff.mpr (ht.trans_lt (by linarith))
  have hz' (h : ℕ) (hh : h ≤ j + 1) : ‖z h‖ ≤ 1 / 96 :=
    ((hz h hh).trans hrad).trans (by norm_num)
  have hfixed (u : ℂ) : l' u j = l j := Function.update_of_ne (by dsimp [j]; omega) _ _
  have hl' (u : ℂ) (a : ℝ) (hea : e ≤ a) (hu : ‖u‖ ≤ a) (h : ℕ) (hh : h ≤ j) :
      ‖l' u h‖ ≤ a := by
    by_cases heq : h = k
    · subst h
      simpa only [l', Function.update_self] using hu
    · simp only [l', Function.update_of_ne heq]
      exact (hl h hh heq).trans hea
  have heq (u : ℂ) (hu : u ∈ ball (0 : ℂ) (2 * e)) :
      scalar u = ζ * (b u).2.1 0 0 / L ∧ Q u - l j = ζ ^ 2 * (b u).2.2 := by
    have hh := coefficientRgReferenceFlowBeta_readouts_eq_of_shellControl C bounds D (l' u) z j (2 * e)
      (by positivity) hε (hl' u _ (by linarith) (mem_ball_zero_iff.mp hu).le) hz' hS
    change scalar u = ζ * (b u).2.1 0 0 / L ∧ Q u - l' u j = ζ ^ 2 * (b u).2.2 at hh
    rwa [hfixed] at hh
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
  have hDS : HasDerivAt scalar dS t :=
    (((LS.hasFDerivAt.comp_hasDerivAt t hb).const_mul ζ).div_const L).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht') (fun u hu => (heq u hu).1))
  have hDQ : HasDerivAt (fun u => Q u - l' u j) dQ t := by
    simp only [hfixed]
    exact ((LQ.hasFDerivAt.comp_hasDerivAt t hb).const_mul (ζ ^ 2)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht') (fun u hu => (heq u hu).2))
  obtain ⟨⟨_, hscalar⟩, _⟩ := hbeta D (l' t) z j e he.le
    ((he₀.trans (min_le_left _ _)).trans (min_le_left _ _)) hmD (hl' t e le_rfl ht)
    (fun h hh => hz' h (by omega)) hS
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + scalar t‖ := by
    have hh := norm_sub_le ((1 : ℂ) + scalar t) (scalar t)
    rw [add_sub_cancel_right, norm_one] at hh
    linarith
  have hnonzero := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hden)
  let dB := dQ / (1 + scalar t) ^ 2 - 2 * Q t * dS / (1 + scalar t) ^ 3
  have hconst : HasDerivAt (fun u => l' u j) 0 t := by simpa only [hfixed] using hasDerivAt_const t (l j)
  have hDB : HasDerivAt beta dB t := by
    have hh := criticalComplexPrescribedReferenceBeta_hasDerivAt_of_generated D l' (fun _ => z) j
      t dQ dS 0 hDQ hDS hconst hnonzero
    simpa only [dB, mul_zero, sub_zero] using hh
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hw : 0 ≤ jetFlowDecay ^ n * e := mul_nonneg (pow_nonneg hq _) he.le
  let B := M * (jetFlowDecay ^ n * e)
  have hB : 0 ≤ B := mul_nonneg hM.le hw
  have hvM : ‖v‖ ≤ B := by
    refine hnorm.trans ?_
    rw [show C.calculusMemoryConstant * jetFlowDecay ^ n * (8 * (C.C₁ * C.CLoc ^ 2) * e) =
      (8 * C.calculusMemoryConstant * T) * (jetFlowDecay ^ n * e) by dsimp [T]; ring]
    exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [le_abs_self (8 * C.calculusMemoryConstant * T)]) hw
  have hnormζ : ‖ζ‖ ≤ 2 := by
    have hn := norm_add_le (1 : ℂ) (z (j + 1))
    rw [norm_one] at hn
    linarith [hz' (j + 1) le_rfl]
  have hDSnorm : ‖dS‖ ≤ (2 / m) * B := by
    have hp : ‖v.2.1 0 0‖ ≤ B :=
      (norm_le_pi_norm (v.2.1 0) 0).trans ((norm_le_pi_norm v.2.1 0).trans
        ((norm_fst_le v.2).trans ((norm_snd_le v).trans hvM)))
    change ‖ζ * v.2.1 0 0 / L‖ ≤ _
    rw [norm_div, norm_mul]
    calc
      _ ≤ (2 * B) / ‖L‖ := div_le_div_of_nonneg_right
        (mul_le_mul hnormζ hp (norm_nonneg _) (by norm_num)) (norm_nonneg _)
      _ ≤ (2 * B) / m := div_le_div_of_nonneg_left (by positivity) hm hmD
      _ = _ := by ring
  have hDQnorm : ‖dQ‖ ≤ 4 * B := by
    change ‖ζ ^ 2 * v.2.2‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hnormζ 2).trans_eq (by norm_num))
      ((norm_snd_le v.2).trans ((norm_snd_le v).trans hvM)) (norm_nonneg _) (by norm_num)
  obtain ⟨_, hQ⟩ := hread D (l' t) z j e he.le (by linarith)
    (hl' t e le_rfl ht) (fun h hh => hz' h (by omega)) hS
  have hQnorm : ‖Q t‖ ≤ 1 + K := by
    have h := norm_add_le (Q t - l' t j) (l' t j)
    rw [sub_add_cancel] at h
    have hsq : e ^ 2 ≤ 1 := (pow_le_pow_left₀ he.le he₁ 2).trans_eq (by norm_num)
    have hgen : ‖Q t - l' t j‖ ≤ K :=
      hQ.trans ((mul_le_mul_of_nonneg_left hsq hK.le).trans_eq (mul_one _))
    exact h.trans ((add_le_add hgen ((hl' t e le_rfl ht j le_rfl).trans he₁)).trans_eq (add_comm _ _))
  have hfirst : ‖dQ / (1 + scalar t) ^ 2‖ ≤ 16 * B := by
    rw [norm_div, norm_pow]
    exact (div_le_div_of_nonneg_right hDQnorm (by positivity)).trans
      ((div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hden 2)).trans_eq (by ring))
  have hsecond : ‖2 * Q t * dS / (1 + scalar t) ^ 3‖ ≤
      16 * (1 + K) * ((2 / m) * B) := by
    rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_two]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hQnorm (by norm_num)) hDSnorm (norm_nonneg _) (by positivity))
      (by positivity)).trans
      ((div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hden 3)).trans_eq (by ring))
  have hBnorm : ‖dB‖ ≤ (16 + 16 * (1 + K) * (2 / m)) * B :=
    ((norm_sub_le _ _).trans (add_le_add hfirst hsecond)).trans_eq (by ring)
  refine ⟨dS, dB, hDS, hDB, hDSnorm.trans ?_, hBnorm.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hB).trans_eq (by dsimp [B, A]; ring)
  · exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hB).trans_eq (by dsimp [B, A]; ring)

end TiltedIsing.Impl.RG
