-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowBrouwer
import Mathlib.Tactic

/-! # Closing the cold physical matching ball -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

private theorem packetFour_chartNorm_le_three_norm (v : PhysicalChartParameter) :
    physicalChartParameterNorm v ≤ 3 * ‖v‖ := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le v.2).trans (norm_snd_le v)) 2
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le v.2).trans (norm_snd_le v)) 2
  unfold physicalChartParameterNorm
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith only [h₁, h₂, h₃, sq_nonneg ‖v‖]

private theorem packetFour_scaledPlus_norm_le
    (q : CriticalNuJet (Fin 2) × CriticalVJet (Fin 2 × Fin 2)) :
    ‖packetFourMatchingParameter (criticalPlusQuadratic q)‖ ≤ ‖q‖ := by
  change max ‖q.1 0 / 4‖ (max ‖q.2 (0, 0)‖ ‖q.2 (0, 1)‖) ≤ ‖q‖
  apply max_le
  · rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans
      ((norm_le_pi_norm _ 0).trans (norm_fst_le _))
  · exact max_le ((norm_le_pi_norm _ (0, 0)).trans (norm_snd_le _))
      ((norm_le_pi_norm _ (0, 1)).trans (norm_snd_le _))

/-- The cold norm bounds give an invariant matching ball with a
prefactor chosen before the temperature amplitude. On this ball the
compact history graph and Brouwer give a matched initial readout with
admissibility at every depth (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_coldMatch_of_trajectoryComparison_and_readoutBudgets
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x})
    (hTrajectory : PhysicalPacketFourTrajectoryComparison support) (hBrouwer : BrouwerFixedPointInput) :
    ∃ S e₀ c κ ρ : ℝ,
      0 < S ∧ 0 < e₀ ∧ 0 < c ∧ 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
    ∀ A : ℝ, 0 < A → ∃ M > 0,
    ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
    s.val ≤ S → ∀ (i : W.weights) (e d : ℝ),
    0 < e → e ≤ e₀ → 0 < d → d ≤ 1 → A * d ≤ min (c * e) (e ^ 2) →
    ∀ (hChart : M * d ≤ b * s.val),
    let K := {v : PhysicalChartParameter | physicalChartParameterNorm v ≤ M * d}
    let y (v : K) : DressedSourceParameter s.val b := ⟨v.val, v.property.trans hChart⟩
    let D (v : K) := physicalNativeShellChart (movingNativeChart (P.O i (y v)))
    ∀ (V : ∀ v : K, JetKernel (D v).shell.p),
    let L (v : K) := (V v).localReadout (infraredScale (criticalHalfCutoff (D v)).shell 0)
    let t (v : K) := (L v).quartic.re
    let B (v : K) := sourceSampledCausalCriticalBeta (D v) (V v)
    let p (v : K) := criticalPlusQuadratic ((L v).nu, fun wa => (L v).slope wa.1 wa.2)
    (∀ v, (V v).PhysicalReal ∧
      (@JetKernel.trim (jetF54SamplingKernel (D v)) _ (V v) (D v).shell 0).normAt
        κ ρ (infraredScale (D v).shell 0) ≤ ENNReal.ofReal (A * d) ∧
      |t v| ≤ A * d ∧ ‖packetFourMatchingParameter (p v) - v.val‖ ≤ A * d) →
    Continuous (fun v => jetFlowLocalEncode (L v)) →
    (∀ j, Continuous (fun u : K × CoefficientRgHistoryCoordinateBall (c * e) =>
      sourceCriticalForcingCoordinate (jetFlowLocalEncode (B u.1
        (sourceCriticalHistoryOfCoordinates (t u.1) (coefficientRgHistoryOfCoordinateBall u.2)) j)))) →
    ∃ (v : K) (x : SourceCriticalCoordinates),
      let H := sourceCriticalHistoryOfCoordinates (t v) x
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D v) H.lambda)
      let z := criticalComplexScalarHistory (D v) (fun j => (H.lambda j : ℂ))
      ‖x‖ ≤ c * e ∧ SourceCriticalHistoryReal H ∧ SourceCriticalForwardStep (B v) H ∧
      L v = (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 ∧
      (∀ j, z j = (R.z j : ℂ) ∧ ‖z j‖ < e ∧ ‖z j‖ < 1/96 ∧ 1 + z j ≠ 0) ∧
      ∀ j, 0 < R.Z j := by
  classical
  obtain ⟨S, e₀, c, C, κ, ρ, hS, he₀, hc, hC, hκ, hκmax, hρ, hTail⟩ :=
    physicalPacketFour_pairedHistory_of_trajectoryComparison support hsupport κmax hTrajectory
  refine ⟨min S 1, e₀, c, κ, ρ, lt_min hS one_pos, he₀, hc, hκ, hκmax, hρ, ?_⟩
  intro A hA
  let L₀ := C * (2 * A + A ^ 2)
  let M := 3 * (L₀ + A) + 1
  have hM : 0 < M := by dsimp only [M, L₀]; positivity
  refine ⟨M, hM, ?_⟩
  intro W s b P hs i e d he he₀' hd hd₁ hdSmall hChart K y D V L t B p hData hL hCont
  let a (v : K) := A*d + infraredScale (criticalHalfCutoff (D v)).shell 0 * |t v| + (t v)^2
  have hSmall (v : K) :=
    hTail W s b P (hs.trans (min_le_left _ _)) i (y v) (V v) (hData v).1
      e (A * d) (t v) he he₀' (mul_nonneg hA.le hd.le) (hdSmall.trans (min_le_right _ _))
      ((hData v).2.2.1.trans (hdSmall.trans (min_le_left _ _))) (hData v).2.1
  choose x hx using hSmall
  have hxnorm (v : K) : ‖x v‖ ≤ L₀ * d := by
    have hScale : infraredScale (criticalHalfCutoff (D v)).shell 0 = s.val / 4 := by
      rw [criticalHalfCutoff_scale, infraredScale_succ]
      change (P.O i (y v)).shell.dStar.val / 2 / (2 : ℝ)^0 / 2 = _
      have hu : (P.O i (y v)).shell.dStar = s := (P.chart i (y v)).1
      rw [hu, pow_zero, div_one]
      ring
    have hScale₁ : infraredScale (criticalHalfCutoff (D v)).shell 0 ≤ 1 := by
      rw [hScale]
      linarith [hs.trans (min_le_right S 1)]
    have ht := (hData v).2.2.1
    have hq := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs, mul_pow] at hq
    have hdSq : d ^ 2 ≤ d := by
      simpa only [pow_two] using mul_le_of_le_one_left hd.le hd₁
    have hSq : (t v)^2 ≤ A^2 * d := hq.trans
      (mul_le_mul_of_nonneg_left hdSq (sq_nonneg A))
    have ha : a v ≤ (2 * A + A^2) * d := by
      dsimp only [a]
      calc
        _ ≤ A*d + |t v| + (t v)^2 := add_le_add
          (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hScale₁)) le_rfl
        _ ≤ A*d + A*d + A^2*d := add_le_add (add_le_add le_rfl ht) hSq
        _ = _ := by ring
    exact (hx v).2.1.trans ((mul_le_mul_of_nonneg_left ha hC.le).trans_eq (by dsimp only [L₀]; ring))
  let q (v : K) := criticalPlusQuadratic (criticalHistoryQuadratic (x v) 0)
  have hΦ (v : K) :
      physicalChartParameterNorm (v.val + packetFourMatchingParameter (q v - p v)) ≤ M*d := by
    have heq : v.val + packetFourMatchingParameter (q v - p v) =
        packetFourMatchingParameter (q v) - (packetFourMatchingParameter (p v) - v.val) := by
      apply Prod.ext
      · simp only [packetFourMatchingParameter, Prod.fst_add, Prod.fst_sub, sub_div]
        abel
      · simp only [packetFourMatchingParameter, Prod.snd_add, Prod.snd_sub]
        abel
    rw [heq]
    have hq₀ : ‖criticalHistoryQuadratic (x v) 0‖ ≤ ‖x v‖ := by
      simpa only [pow_zero, one_mul] using criticalHistoryQuadratic_le (x v) 0
    have hq := (packetFour_scaledPlus_norm_le (criticalHistoryQuadratic (x v) 0)).trans
      (hq₀.trans (hxnorm v))
    calc
      _ ≤ 3 * ‖packetFourMatchingParameter (q v) - (packetFourMatchingParameter (p v) - v.val)‖ :=
        packetFour_chartNorm_le_three_norm _
      _ ≤ 3 * (L₀ * d + A * d) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add hq (hData v).2.2.2)) (by norm_num)
      _ ≤ M * d := by dsimp only [M]; nlinarith only [hd.le]
  obtain ⟨v, hr, hf, hi⟩ := physicalPacketFour_match_of_finitePrefix_of_selfMap
    hBrouwer P i (mul_pos hM hd) hChart V x (fun v => (hData v).1) (fun v =>
      ⟨(hx v).1, (hx v).2.2.1, (hx v).2.2.2.1, (hx v).2.2.2.2.1⟩) hL hCont hΦ
  have hAdm := (hx v).2.2.2.2.2.2
  exact ⟨v, x v, (hx v).1, hr, hf, hi,
    fun j => ⟨(hAdm.1 j).1, (hAdm.1 j).2.2⟩, hAdm.2.1⟩

end TiltedIsing.Impl.RG.Packet3
