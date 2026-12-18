-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowFlatForcing
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Quantitative decay for the real history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Filter
open scoped ENNReal Topology

private theorem packetFour_trimNorm_le_of_weights_le {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) {s κ κ' ρ ρ' : ℝ} (hs : 0 ≤ s)
    (hκ : κ ≤ κ') (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ') :
    V.normAt κ ρ s ≤ V.normAt κ' ρ' s := by
  refine (V.normAt_le_of_spatialWeight_le (ρ := ρ) hs hκ).trans ?_
  unfold JetKernel.normAt
  apply ENNReal.tsum_le_tsum
  intro n
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρ' _) (Real.rpow_nonneg hs _))) le_rfl

/-- On each supplied native chart the real paired history is determined
by the backward tails. Its mass, slope, and quartic-increment coordinates
have the sharp flat-forcing size. The same history gives the limiting
quartic and the all-depth reference ratios (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]).
The projected endpoint budget is on the actual trim of the supplied
endpoint; the scale, activity and norm constants precede the member. -/
theorem physicalPacketFour_pairedHistory_of_trajectoryComparison
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x})
    (hTrajectory : PhysicalPacketFourTrajectoryComparison support) :
    ∃ S e₀ c C κ ρ : ℝ,
      0 < S ∧ 0 < e₀ ∧ 0 < c ∧ 0 < C ∧ 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (V : JetKernel D.shell.p), V.PhysicalReal →
          ∀ (e δ t : ℝ), 0 < e → e ≤ e₀ → 0 ≤ δ → δ ≤ e ^ 2 → |t| ≤ c * e →
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          let B := sourceSampledCausalCriticalBeta D V
          let a := δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2
          ∃ x : SourceCriticalCoordinates, ‖x‖ ≤ c * e ∧ ‖x‖ ≤ C * a ∧
            SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
            SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
            (∀ x' : SourceCriticalCoordinates, ‖x'‖ ≤ c * e →
              SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x') →
              SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x') → x' = x) ∧
            (∃ l : ℝ, Tendsto (criticalHistoryQuadratic x) atTop (𝓝 0) ∧
              Tendsto (criticalHistoryQuartic t x.2.2) atTop (𝓝 l) ∧
              (∀ j, ‖criticalHistoryQuadratic x j‖ +
                |criticalHistoryQuartic t x.2.2 (j + 1) - criticalHistoryQuartic t x.2.2 j| +
                |criticalHistoryQuartic t x.2.2 j - l| ≤ C * a * criticalTailRatio ^ j) ∧
              |l - t| ≤ C * a) ∧
            (let H := sourceCriticalHistoryOfCoordinates t x
             let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
             let z := criticalComplexScalarHistory D (fun k => (H.lambda k : ℂ))
             (∀ k, z k = (R.z k : ℂ) ∧ ‖z k‖ ≤ C * (|t| + a) ^ 2 ∧
               ‖z k‖ < e ∧ ‖z k‖ < 1 / 96 ∧ 1 + z k ≠ 0) ∧
             (∀ k, 0 < R.Z k) ∧ ∀ k, |R.Z (k + 1) / R.Z k - 1| ≤ C * (|t| + a) ^ 2) := by
  obtain ⟨S₁, e₁, c, R, κ₁, ρ₁, hS₁, he₁, hc, hR, hκ₁, hκ₁max, hρ₁, hTail⟩ :=
    physicalPacketFour_backwardTails_of_trajectoryComparison support hsupport κmax hTrajectory
  obtain ⟨S₂, e₂, L, κ₂, ρ₂, hS₂, he₂, hL, hκ₂, hκ₂max, hρ₂, hFlat⟩ :=
    physicalPacketFour_sharpFlatForcing_of_trajectoryComparison support hsupport κmax hTrajectory
  let r := max 1 c
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  let d := criticalFlowHistoryDecayConstant
  let A := 2 * (criticalTailConstant * L)
  let q := max 1 (d * A)
  let C := max ((2 + d) * A) (R * q ^ 2)
  have hd : 0 ≤ d := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hA : 0 < A := mul_pos two_pos (mul_pos
    (zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))) hL)
  have hC : 0 < C := (mul_pos (by linarith) hA).trans_le (le_max_left _ _)
  refine ⟨min S₁ S₂, min e₁ (e₂ / r), c, C, max κ₁ κ₂, max ρ₁ ρ₂,
    lt_min hS₁ hS₂, lt_min he₁ (div_pos he₂ hr),
    hc, hC, hκ₁.trans_le (le_max_left _ _), max_le hκ₁max hκ₂max,
    hρ₁.trans (le_max_left _ _), ?_⟩
  intro W s b P hs i y D V hV e δ t he he₀ hδ hδe ht hTrim B a
  let u := infraredScale D.shell 0
  let T := @JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0
  have hu : 0 ≤ u := (div_pos D.shell.dStar.property (by positivity)).le
  have hTrim₁ := (packetFour_trimNorm_le_of_weights_le T hu
    (le_max_left κ₁ κ₂) (zero_le_one.trans hρ₁) (le_max_left ρ₁ ρ₂)).trans hTrim
  have hTrim₂ := (packetFour_trimNorm_le_of_weights_le T hu
    (le_max_right κ₁ κ₂) (zero_le_one.trans hρ₂) (le_max_right ρ₁ ρ₂)).trans hTrim
  obtain ⟨x, hx, hxReal, hxStep, hUnique, ⟨hz, hZ, hRatio⟩, hxForce⟩ :=
    hTail W s b P (hs.trans (min_le_left _ _)) i y V hV
      e δ t he (he₀.trans (min_le_left _ _)) hδ hδe ht hTrim₁
  have ht' : |t| ≤ r * e := ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
  have he' : e ≤ r * e := le_mul_of_one_le_left he.le (le_max_left _ _)
  have he₂' : r * e ≤ e₂ := by
    rw [mul_comm]
    exact (le_div_iff₀ hr).mp (he₀.trans (min_le_right _ _))
  have hxM : ‖x‖ ≤ A * a := by
    calc
      _ ≤ 2 * (criticalTailConstant * (L * a)) :=
        hxForce (L * a) (hFlat W s b P (hs.trans (min_le_right _ _)) i y V
          (r * e) δ t (mul_pos hr he) he₂' hδ
          (hδe.trans (pow_le_pow_left₀ he.le he' 2)) ht' hTrim₂)
      _ = _ := by dsimp only [A]; ring
  obtain ⟨hQ, hQuartic, hDecay, hLimit⟩ := criticalHistory_decay_estimate_of_weighted_bound t x hxM
  have ha : 0 ≤ a := add_nonneg (add_nonneg hδ
    (mul_nonneg (div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).le
      (abs_nonneg _))) (sq_nonneg _)
  have hA_C : A ≤ C :=
    (le_mul_of_one_le_left hA.le (by linarith)).trans (le_max_left _ _)
  have hd_C : d * A ≤ C :=
    (mul_le_mul_of_nonneg_right (by linarith : d ≤ 2 + d) hA.le).trans (le_max_left _ _)
  let M := |t| + d * ‖x.2.2‖
  have hM : M ≤ q * (|t| + a) := by
    have hm : ‖x.2.2‖ ≤ A * a :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hxM
    calc
      M ≤ |t| + (d * A) * a := by
        dsimp only [M]
        rw [mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hd)
      _ ≤ q * |t| + q * a := add_le_add
        (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
      _ = _ := by ring
  have hRatioBound : R * M ^ 2 ≤ C * (|t| + a) ^ 2 := by
    calc
      _ ≤ R * (q * (|t| + a)) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (mul_nonneg hd (norm_nonneg _))) hM 2) hR.le
      _ = (R * q ^ 2) * (|t| + a) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  refine ⟨x, hx, hxM.trans (mul_le_mul_of_nonneg_right hA_C ha), hxReal, hxStep, hUnique,
    ⟨_, hQ, hQuartic, fun j => (hDecay j).trans ?_, hLimit.trans ?_⟩, ?_⟩
  · change (2 + d) * (A * a) * criticalTailRatio ^ j ≤ _
    rw [← mul_assoc (2 + d) A a]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ha) (pow_nonneg criticalTailRatio_pos.le _)
  · change d * (A * a) ≤ _
    rw [← mul_assoc d A a]
    exact mul_le_mul_of_nonneg_right hd_C ha
  · exact ⟨fun k => ⟨(hz k).1, (hz k).2.1.trans hRatioBound, (hz k).2.2⟩,
      hZ, fun k => (hRatio k).trans hRatioBound⟩

end TiltedIsing.Impl.RG.Packet3
