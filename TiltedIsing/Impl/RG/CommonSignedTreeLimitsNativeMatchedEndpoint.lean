-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsNativeHistoryBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsNativeMatchedOutput
import TiltedIsing.Impl.RG.CriticalFlowPhysicalContraction
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3SelectedHistory
import Mathlib.Tactic

/-! # The native-chart causal match from a selected native history

At a member, a real causal history on the native chart
`physicalNativeShellChart (movingNativeChart (P.O i y))` with coordinates and initial
quartic of size `d`, and an initial trim of size `d`, is the history of a causal
sampled matched output on that chart with uniform constants and activity `d`.
This is the `matchedEndpoint` premise of
`physicalT3_nativeZeroSource_on_selectedMember_below_cap_of_uvSeed_and_matchedEndpoint`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

theorem physicalPacketFour_nativeMatchedEndpoint_of_selectedHistory
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x}) :
    ∃ (S e₀ C₀ κT ρT cT : ℝ), 0 < S ∧ 0 < e₀ ∧ 0 < C₀ ∧ 0 < κT ∧ κT ≤ κmax.val ∧
      1 ≤ ρT ∧ 0 < cT ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let G := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (V : JetKernel G.shell.p) (x : SourceCriticalCoordinates) (d : ℝ),
          let t := (V.localReadout (infraredScale (criticalHalfCutoff G).shell 0)).quartic.re
          let H := sourceCriticalHistoryOfCoordinates t x
          let R := criticalCausalNormalization (criticalCanonicalNormalizationJet G H.lambda)
          0 < d → d ≤ e₀ → ‖x‖ ≤ d → |t| ≤ d →
          (@JetKernel.trim (jetF54SamplingKernel G) _ V G.shell 0).normAt
            κT ρT (infraredScale G.shell 0) ≤ ENNReal.ofReal (cT * d) →
          SourceCriticalHistoryReal H →
          SourceCriticalForwardStep (sourceSampledCausalCriticalBeta G V) H →
          V.localReadout (infraredScale (criticalHalfCutoff G).shell 0) =
            (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 →
          ∃ (κF ρF : ℝ) (O : CoefficientRgSampledMatchedBulkFlowOutput G κF ρF),
            O.FlowIsCausal ∧ O.initialInteraction = V ∧
            O.UniformBounds C₀ criticalHistoryExponent ∧ O.dBeta = d := by
  obtain ⟨S, eN, L, K, hS, heN, hL, hKκ, hN⟩ :=
    physicalPacketFour_nativeHistoryBounds_of_initialTrim support hsupport κmax
  let c := criticalFlowHistoryDecayConstant
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  let e₁ := min eN 1
  have he₁ : 0 < e₁ := lt_min heN one_pos
  have he₁1 : e₁ ≤ 1 := min_le_right _ _
  let C₀ := max (3 + c) (L * (1 + c) ^ 2)
  have hC₀ : 0 < C₀ := lt_max_of_lt_left (by positivity)
  let e₀ := min (e₁ ^ 2 / (1 + c)) (min (1 / (2 * C₀)) (1 / 2))
  have he₀ : 0 < e₀ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  refine ⟨S, e₀, C₀, K.κ, K.ρ, 3 * K.cS, hS, he₀, hC₀, K.κ_pos, hKκ, K.rho_ge_one,
    by have := K.cS_pos; positivity, ?_⟩
  intro W s b P hs i y G V x d t H R hd hde hx ht hTrim hReal hForward hInitial
  have hd1 : (1 + c) * d ≤ e₁ ^ 2 := by
    have h := hde.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have he₁sq : e₁ ^ 2 ≤ e₁ := by nlinarith
  have hdc : (1 + c) * d ≤ e₁ := hd1.trans he₁sq
  have hde₁ : d ≤ e₁ := (le_mul_of_one_le_left hd.le (le_add_of_nonneg_right hc)).trans hdc
  have hdsq : d ≤ e₁ ^ 2 := (le_mul_of_one_le_left hd.le (le_add_of_nonneg_right hc)).trans hd1
  let MP : CoefficientRgMatchedFlowParameters :=
    { Cd := d, cd := 1, C := C₀, Cd_pos := hd, cd_pos := one_pos, C_pos := hC₀,
      rDecay := criticalHistoryExponent,
      rDecay_pos := by norm_num [criticalHistoryExponent],
      s₀ := ⟨1, one_pos⟩, bStar := 0, κ := K.κ, ρ := e₁, ε := e₁,
      a := ⟨1, one_pos⟩, c := ⟨1, one_pos⟩, r := ⟨1, one_pos⟩ }
  have hact : MP.Cd * Real.exp (-MP.cd * Real.rpow 0 (2 / 5 : ℝ)) = d := by
    change d * Real.exp (-1 * (0 : ℝ) ^ (2 / 5 : ℝ)) = d
    rw [Real.zero_rpow (by norm_num)]
    simp
  have hSmall : SourceCriticalHistorySmall H MP.ε MP.ρ := by
    have h := sourceCriticalHistorySmall_of_coordinates hd.le hde₁
      (show |t| + c * d ≤ e₁ by nlinarith only [ht, hdc]) x hx
    exact ⟨h.1, h.2.1.trans (ENNReal.ofReal_le_ofReal hde₁), h.2.2.1.trans hde₁, le_rfl⟩
  have hInputs : CoefficientRgSampledMatchedHistoryInputs MP G V t d d x := by
    refine physicalPacketFive_c3SelectedHistoryInputs_of_rateBounds MP G V t d L x hd hL
      hde₁ le_rfl hx ht hdc (le_max_left _ _) (le_max_right _ _) hReal hForward hInitial ?_ ?_
    · intro e he heε hl j
      exact ((hN W s b P (hs.trans le_rfl) i y).1 H.lambda e he
        (heε.trans (min_le_left _ _)) hl).2 j
    · exact (hN W s b P hs i y).2 V H e₁ e₁ d K.κ e₁ he₁ (min_le_left _ _) he₁.le hSmall
        hd.le hde₁ le_rfl he₁.le (he₁1.trans K.rho_ge_one) hTrim
  have hCd : MP.C * (MP.Cd * Real.exp (-MP.cd * Real.rpow 0 (2 / 5 : ℝ))) ^ 2 < 1 := by
    rw [hact]
    change C₀ * d ^ 2 < 1
    have h1 : C₀ * d ≤ 1 / 2 := by
      have h := hde.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    have h2 : d ≤ 1 / 2 := hde.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  obtain ⟨O, hCausal, hBounds, hV, hβ⟩ :=
    nativeSampledMatchedOutput_of_historyInputs MP G i.val V x 0 t d hd.le hdsq rfl hCd
      (by rw [hact]; exact hInputs)
  exact ⟨MP.κ, MP.ρ, O, hCausal, hV, hBounds, hβ.trans hact⟩

end TiltedIsing.Impl.RG.Packet3
