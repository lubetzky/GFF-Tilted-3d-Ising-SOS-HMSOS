-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorNativeLocalBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHistoryBudgets
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdinaryHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdinaryBudget
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedPhysicalHistory
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import Mathlib.Tactic

/-! # Running budgets from a causal match on the native seed -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open scoped ENNReal

/-- Propagate the incoming budgets along a causal match of the same seed.
At each step, the incoming budgets determine the slow action through the
next depth. That action transfers the matched local bounds before either
next preparation is estimated. -/
theorem incomingBudgets_and_bulkDictionary_through_of_matchedSeed :
    ∃ κCap > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κCap →
    ∃ cR > (0 : ℝ), ∀ {ρ c₁ cΓ : ℝ}, 0 < ρ → 0 ≤ c₁ → 0 < cΓ →
      4*(Real.sqrt cΓ/ρ) ≤ 1/4 →
      (2 : ℝ)^(-(15/16 : ℝ)) + 4*cR*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2 ≤ 7/8 →
      ∃ δ > (0 : ℝ), ∀ {η ε x : ℝ}, 0 < x → x ≤ δ → x ≤ (6*ρ^2+ρ^4)*ε →
      ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (K : PosWord → Raw)
        (cP : ℝ) (k J : ℕ), 0 < k → k ≤ J →
        let D := physicalNativeShellChart A
        let g := PhysicalT2BulkHistory.shells A V
        let H := PhysicalT2BulkHistory.prescription A V
        let s := infraredScale D.shell
        let N := PhysicalT2BulkHistory.normalized A V
        let S := coefficientRgSampledIntegratedKernel D g H V
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        ∀ {κFlow ρFlow C r : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow),
        O.FlowIsCausal → V.PhysicalReal → O.initialInteraction = V →
        O.UniformBounds C r → 0 < r →
        (6*ρ^2+ρ^4)*(2*(C*O.dBeta)) ≤ x → C*O.dBeta^2 ≤ η →
        IncomingHistoryControls A V K κ ρ c₁ cΓ cP η ε →
        (∀ j ≤ k, IncomingBudget A V K κ ρ c₁ cΓ η ε j) →
        ((N k).trim D.shell k).normAt κ ρ (s k) ≤ ENNReal.ofReal x →
        ((S k).trim D.shell k).normAt κ ρ (s k) ≤ ENNReal.ofReal x →
        (∀ j ≤ J, IncomingBudget A V K κ ρ c₁ cΓ η ε j) ∧
        (∀ j, k ≤ j → j ≤ J →
          ((N j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x ∧
          ((S j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x) ∧
        (∀ j ≤ J, BulkShellControlAt A V κ c₁ cΓ cP j) ∧ BulkDictionaryThrough A V K J
    := by
  obtain ⟨κOrd, hκOrd, hOrd⟩ := physicalT3_ordinaryInputs_through_of_smallPrescribedLocals
  obtain ⟨κBudget, hκBudget, hBudget⟩ := incomingBudgets_through_of_preparations_and_referenceBounds
  refine ⟨min κOrd κBudget, lt_min hκOrd hκBudget, ?_⟩
  intro κ hκ hκCap
  obtain ⟨cR, hcR, hOrd⟩ := hOrd κ hκ (hκCap.trans (min_le_left _ _))
  refine ⟨cR, hcR, ?_⟩
  intro ρ c₁ cΓ hρ hc₁ hcΓ hGram hGap
  obtain ⟨δ, hδ, hOrd⟩ := hOrd hρ hc₁ hcΓ hGram hGap
  refine ⟨δ, hδ, ?_⟩
  intro η ε x hx hxδ hxε A V K cP k J hk hkJ D g H s N S sampler
  let _ : JetSamplingKernel := sampler
  intro κFlow ρFlow C r O hCausal hV hSeed hUniform hr hLocCap hRatCap hHistory hBase hN hS
  obtain ⟨hSmall, hOrd⟩ := hOrd x hx hxδ
  have hMargin : ENNReal.ofReal (2*x) < ENNReal.ofReal (3*x) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3*x)).mpr (by linarith)
  have hRatio (j : ℕ) : ‖O.prescribedHistory.normalization j - 1‖ ≤ η := by
    rw [O.normalization_eq_referenceRatio_of_causal hCausal j,
      ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact (hUniform.2.2.2 j).trans hRatCap
  have dictionary (j : ℕ) (hIn : ∀ i ≤ j, IncomingBudget A V K κ ρ c₁ cΓ η ε i) :
      BulkDictionaryThrough A V K j :=
    bulkDictionary_of_budgets_and_shellControls A V K j hκ hρ hc₁ hcΓ hGram hIn
      (fun i hi => hHistory.shell i (hIn i hi))
  have advance (j : ℕ) (hkj : k ≤ j)
      (hIn : ∀ i ≤ j, IncomingBudget A V K κ ρ c₁ cΓ η ε i)
      (hNj : ((N j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x)
      (hSj : ((S j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x) :
      (∀ i ≤ j+1, IncomingBudget A V K κ ρ c₁ cΓ η ε i) ∧
      ((N (j+1)).trim D.shell (j+1)).normAt κ ρ (s (j+1)) ≤ ENNReal.ofReal x ∧
      ((S (j+1)).trim D.shell (j+1)).normAt κ ρ (s (j+1)) ≤ ENNReal.ofReal x := by
    have hD := dictionary j hIn
    have hMatched := physicalT3_matched_prefix_of_seed_and_dictionary A V (j+1) O hCausal hV hSeed
      (fun i hi => (hD.2.1 i (Nat.le_of_lt_succ hi)).1) hD.1
    have hLocal (i : ℕ) (hi : i ≤ j+1) :
        (6*ρ^2+ρ^4) * ((H.localCoefficients i).magnitude : ℝ) ≤ x :=
      (mul_le_mul_of_nonneg_left
        (physicalT3_nativeLocalMagnitude_le_of_matchedSeed_and_dictionary
          A V K j O hCausal hV hSeed hUniform hr hD i hi) (by positivity)).trans hLocCap
    have hQ : ‖(H.localCoefficients (j+1)).quartic‖ ≤ ε := by
      let L := H.localCoefficients (j+1)
      have hL : (L.magnitude : ℝ) ≤ ε := le_of_mul_le_mul_left
        ((hLocal (j+1) le_rfl).trans hxε) (by positivity : 0 < 6*ρ^2+ρ^4)
      exact (norm_snd_le (jetFlowLocalEncode L).2).trans
        ((norm_snd_le (jetFlowLocalEncode L)).trans ((jetFlowLocalEncode_norm_le_magnitude L).trans hL))
    obtain ⟨hShell, _, _, hDiv⟩ := hHistory.shell j (hIn j le_rfl)
    have hNextRatio : ‖H.normalization j-1‖ ≤ η := by
      change ‖PhysicalT2BulkHistory.divisor A V j-1‖ ≤ η
      rw [hMatched.2.2 j (Nat.lt_succ_self j)]
      exact hRatio j
    have same (i : ℕ) (hji : j ≤ i) (hi : i < j+1) : i = j := by omega
    have hOrd' := hOrd A V j (j+1) (hk.trans_le hkj) (Nat.le_succ j)
      (fun i hji hi => (same i hji hi).symm ▸ hShell)
      (fun i hji hi => (same i hji hi).symm ▸ hDiv)
      (fun i _ hi => hLocal i hi) hNj hSj
    obtain ⟨hNextN, hNextS, hNative, hSampled⟩ := hOrd' (j+1) (Nat.le_succ j) le_rfl
    refine ⟨?_, hNextN, hNextS⟩
    apply hBudget A V K j (j+1) hκ (hκCap.trans (min_le_right _ _)) hρ hc₁ hcΓ hGram
      (show 0 < 3*x by positivity) hSmall hHistory hIn
    · intro i hji hi
      have he := same i hji hi
      subst i
      exact ⟨hNextRatio, hQ⟩
    · intro i hji hi
      have he := same i hji hi
      subst i
      exact ⟨hNative.trans_lt hMargin, hSampled.trans hMargin.le⟩
  have through (j : ℕ) (hkj : k ≤ j) :
      (∀ i ≤ j, IncomingBudget A V K κ ρ c₁ cΓ η ε i) ∧
      ((N j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x ∧
      ((S j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal x := by
    induction j, hkj using Nat.le_induction with
    | base => exact ⟨hBase, hN, hS⟩
    | succ j hkj ih => exact advance j hkj ih.1 ih.2.1 ih.2.2
  have hIn := (through J hkJ).1
  exact ⟨hIn, fun j hkj _ => (through j hkj).2,
    fun j hj => hHistory.shell j (hIn j hj), dictionary J hIn⟩

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
