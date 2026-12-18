-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # The planar input budget in the running mixed channel -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The estimate controls the actual planar ordinary input used in
the source-only recursion, with its prescribed local part included.
The degree reserve and the ordinary branching threshold are available at
the same calculus constants. The smallness threshold precedes the
chart, history, interaction and shell (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGSampledSourceFreeInput_branchingBudget_of_sampledFlow
    (C : JetFlowConstants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ 4 * Real.sqrt C.cΓ ≤ C.ρ ∧
    ∀ (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
      (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
      (δ : ℝ) (hδ : 0 ≤ δ) (_ : δ ≤ η) (J : ℕ),
      @JetFlowTheorem1StatementWithSampling (jetF54SamplingKernel D) _
        C (sourceRGPairing D g)
        D.shell H V J (B * δ) δ →
      (∀ j ≤ J + 1, ((H.localCoefficients j).magnitude : ℝ) ≤ B * δ) →
      ∀ j ≤ J + 1,
      let s := infraredScale D.shell j
      let U := sourceRGSourceFreeInput D g H V j
      U.FiniteAt C.κ C.ρ s ∧ (U.normAt C.κ C.ρ s).toReal ≤ K * δ ∧
        (C.c₁ / C.cΓ) * (U.normAt C.κ C.ρ s).toReal ≤ 1 / 4 := by
  have hDecay₀ : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hDecay : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hCLoc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hC₁ : 0 ≤ C.C₁ := by
    unfold JetFlowConstants.C₁ JetFlowConstants.cR
    positivity [C.cS_pos, C.mom₁_pos, C.c₁_pos, C.cΓ_pos, sub_pos.mpr hDecay]
  let K := 3 * C.cS + C.C₁ * (C.CLoc * B) ^ 2 + C.CLoc * B
  have hK : 0 < K := by dsimp [K]; positivity [C.cS_pos]
  let a := (C.c₁ / C.cΓ) * K
  have ha : 0 < a := mul_pos (div_pos C.c₁_pos C.cΓ_pos) hK
  let η := min 1 (1 / (4 * a))
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hDegree : 4 * Real.sqrt C.cΓ ≤ C.ρ := by
    have h := C.gram_reserve
    rw [← mul_div_assoc] at h
    simpa only [one_mul] using (div_le_iff₀ hρ).mp (h.trans (by norm_num : (0.09 : ℝ) ≤ 1))
  refine ⟨K, η, hK, lt_min one_pos (by positivity), hDegree, ?_⟩
  intro D g H V δ hδ hη J hFlow hLocal j hj s U
  let := jetF54SamplingKernel D
  have hs : 0 < s := by
    change 0 < (D.shell.dStar : ℝ) / (2 : ℝ) ^ j
    exact div_pos D.shell.dStar.property (pow_pos (by norm_num) _)
  have hδ₁ : δ ≤ 1 := hη.trans (min_le_left _ _)
  have hLoc := (JetKernel.localize_normAt_le D.shell.p C.κ C.ρ s hs (H.localCoefficients j)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLocal j hj) hCLoc))
  have hIr : ((sourceRGIntegration D g).irrelevantFlow D.shell H V j).normAt C.κ C.ρ s ≤
      ENNReal.ofReal (jetFlowDecay ^ j * (3 * C.cS * δ) + C.C₁ * (C.CLoc * (B * δ)) ^ 2) :=
    hFlow.1 j hj
  have hU : U.normAt C.κ C.ρ s ≤ ENNReal.ofReal (K * δ) := by
    change ((JetKernel.localize D.shell.p s (H.localCoefficients j)).add
      ((sourceRGIntegration D g).irrelevantFlow D.shell H V j)).normAt C.κ C.ρ s ≤ _
    refine ((JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans (add_le_add hLoc hIr)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity [C.cS_pos])]
    apply ENNReal.ofReal_le_ofReal
    have hFirst := mul_le_mul_of_nonneg_right (pow_le_one₀ hDecay₀ hDecay.le (n := j))
      (show 0 ≤ 3 * C.cS * δ by positivity [C.cS_pos])
    have hSecond : C.C₁ * (C.CLoc * (B * δ)) ^ 2 ≤ (C.C₁ * (C.CLoc * B) ^ 2) * δ := by
      rw [show C.C₁ * (C.CLoc * (B * δ)) ^ 2 = (C.C₁ * (C.CLoc * B) ^ 2) * δ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]) (by positivity)
    change C.CLoc * (B * δ) +
      (jetFlowDecay ^ j * (3 * C.cS * δ) + C.C₁ * (C.CLoc * (B * δ)) ^ 2) ≤ K * δ
    calc
      _ ≤ C.CLoc * (B * δ) + (3 * C.cS * δ + C.C₁ * (C.CLoc * B) ^ 2 * δ) :=
        add_le_add le_rfl (add_le_add (by simpa only [one_mul] using hFirst) hSecond)
      _ = _ := by dsimp only [K]; ring
  have hUreal := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK.le hδ) hU
  refine ⟨hU.trans_lt ENNReal.ofReal_lt_top, hUreal, ?_⟩
  refine (mul_le_mul_of_nonneg_left hUreal (div_nonneg C.c₁_pos.le C.cΓ_pos.le)).trans ?_
  change (C.c₁ / C.cΓ) * (K * δ) ≤ _
  rw [← mul_assoc]
  change a * δ ≤ 1 / 4
  have := (le_div_iff₀ (show 0 < 4 * a by positivity)).mp (hη.trans (min_le_right _ _))
  linarith only [this]

end TiltedIsing.Impl.RG

end
