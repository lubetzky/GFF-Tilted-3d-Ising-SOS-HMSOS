-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowTwoHistory
public import TiltedIsing.Impl.RG.CriticalFlowNativeReference
public import TiltedIsing.Impl.RG.CriticalFlowFlatTrajectory
import TiltedIsing.Impl.RG.CriticalFlowConditionalAssembly
import Mathlib.Tactic

/-! # Backward tails on the native chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- Choose the contraction and reference admissibility radii before the
 member and depth. The backward-tail solution on each native chart
has the prescribed real quartic and is unique in the same weighted ball.
The last norm inequality transfers the forcing on the flat input to this
same solution (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFour_backwardTails_of_trajectoryComparison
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
          ∃ x : SourceCriticalCoordinates, ‖x‖ ≤ c * e ∧
            SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
            SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
            (∀ x' : SourceCriticalCoordinates, ‖x'‖ ≤ c * e →
              SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x') →
              SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x') → x' = x) ∧
            (let H := sourceCriticalHistoryOfCoordinates t x
             let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
             let z := criticalComplexScalarHistory D (fun k => (H.lambda k : ℂ))
             (∀ k, z k = (R.z k : ℂ) ∧ ‖z k‖ ≤ C * (|t| + criticalFlowHistoryDecayConstant * ‖x.2.2‖) ^ 2 ∧
               ‖z k‖ < e ∧ ‖z k‖ < 1 / 96 ∧ 1 + z k ≠ 0) ∧
             (∀ k, 0 < R.Z k) ∧ ∀ k, |R.Z (k + 1) / R.Z k - 1| ≤ C * (|t| + criticalFlowHistoryDecayConstant * ‖x.2.2‖) ^ 2) ∧
            ∀ M : ℝ, (∀ j, criticalFlowHistoryWeight j *
                ‖jetFlowLocalEncode (B (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤ M) →
              ‖x‖ ≤ 2 * (criticalTailConstant * M) := by
  obtain ⟨S₁, e₁, L, hS₁, he₁, hL, κ, ρ, hκ, hκmax, hρ, hTwo⟩ :=
    physicalPacketFour_realTwoHistory_of_flatReference support hsupport κmax
      (physicalPacketFour_flatReferenceCancellation_of_trajectoryComparison
        support hsupport hTrajectory)
  obtain ⟨c, hc, S₂, hS₂, e₂, he₂, _, hThreshold⟩ :=
    sourceCriticalFlow_thresholds_from_force_constant (show 0 < 2 * L by positivity)
  obtain ⟨S₃, e₃, C, hS₃, he₃, hC, hRatios⟩ :=
    criticalReference_admissible_on_packetOneMember support hsupport
  refine ⟨min S₁ (min S₂ S₃), min e₁ (min e₂ e₃), c, C, κ, ρ,
    lt_min hS₁ (lt_min hS₂ hS₃), lt_min he₁ (lt_min he₂ he₃),
    hc, hC, hκ, hκmax, hρ, ?_⟩
  intro W s b P hs i y D V hV e δ t he he₀ hδ hδe ht hTrim B
  simp only [le_min_iff] at hs he₀
  obtain ⟨hs₁, hs₂, hs₃⟩ := hs
  obtain ⟨he₁', he₂', he₃'⟩ := he₀
  let u := infraredScale (criticalHalfCutoff D).shell 0
  have hu : u = s.val / 4 := by
    rw [show u = _ from criticalHalfCutoff_scale D 0, infraredScale_succ]
    change (P.O i y).shell.dStar.val / 2 / (2 : ℝ)^0 / 2 = _
    have hOuter : (P.O i y).shell.dStar = s := (P.chart i y).1
    rw [hOuter, pow_zero, div_one]
    ring
  have hu₀ : 0 ≤ u := by rw [hu]; exact (div_pos s.property (by norm_num)).le
  have hus : u ≤ S₂ := by rw [hu]; linarith [s.property]
  obtain ⟨hr, hre, ht', hsize, hlip⟩ := hThreshold u e δ t
    hu₀ hus he he₂' hδ hδe ht
  have hTwo' := hTwo W s b P hs₁ i y V e δ he he₁' hδ hδe hTrim
  have widen {H : SourceCriticalHistory} (hH : SourceCriticalHistorySmall H e (c * e)) :
      SourceCriticalHistorySmall H e e :=
    ⟨hH.1, hH.2.1.trans (ENNReal.ofReal_le_ofReal hre), hH.2.2.1.trans hre, le_rfl⟩
  have hSmall : SourceCausalCriticalTwoHistory D V e (c * e) δ (2 * L) := by
    refine ⟨fun H hReal hH => (hTwo'.1 H hReal (widen hH)).trans ?_, ?_⟩
    · apply ENNReal.ofReal_le_ofReal
      change L * (δ + e * (e + u) + e ^ 2) ≤ 2 * L * (δ + e * (c * e + u) + e ^ 2)
      have h₁ := mul_nonneg he.le hu₀
      have h₂ := mul_nonneg he.le hr
      have h₃ : δ + e * (e + u) + e ^ 2 ≤ 2 * (δ + e * (c * e + u) + e ^ 2) := by
        nlinarith only [hδ, h₁, h₂]
      calc
        _ ≤ L * (2 * (δ + e * (c * e + u) + e ^ 2)) :=
          mul_le_mul_of_nonneg_left h₃ hL.le
        _ = _ := by ring
    · intro H H' hReal hReal' hH hH' hInitial
      refine (hTwo'.2 H H' hReal hReal' (widen hH) (widen hH') hInitial).trans ?_
      have hf : L * (e + u + δ / e) ≤ 2 * L * (e + u + δ / e) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hf) (sourceCriticalHistoryDistance H H')
  obtain ⟨x, hx, hxReal, hxStep, hUnique, hForce⟩ :=
    sourceCriticalFlow_existsUnique_of_twoHistory D V hV he hr hre (by positivity) hδ ht'
      hSmall hsize hlip
  have hDecay : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hM : |t| + criticalFlowHistoryDecayConstant * ‖x.2.2‖ ≤ e :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (((le_max_right _ _).trans (le_max_right _ _)).trans hx) hDecay)).trans ht'
  obtain ⟨hz, hZ, hRatio⟩ := hRatios W s b P hs₃ i y t e x he he₃' hM
  exact ⟨x, hx, hxReal, hxStep, hUnique, ⟨hz, hZ, hRatio⟩, hForce⟩

end TiltedIsing.Impl.RG.Packet3
