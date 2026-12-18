-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import TiltedIsing.Impl.RG.JetKernelLocalBound
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Incoming chart budget from the bulk estimate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The sampled bulk estimate controls the periodized full input to
each shell, including the bare annulus and the stopping scale. Its
constant controls all smaller chart weights, so a single bulk estimate
can be used for the winding and vacuum reserves. The coefficient bound is stated for the prescribed history
that appears in the integration, including any outer-chart change of
units (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledIncomingChart_le_of_theoremOne
    (C : JetFlowConstants) (D : AdaptedInfraredCutoffData)
    (g : ℕ → JetKernelOneStepPairingData D.shell.p)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hphase : ∀ n a i x, ‖phase n a i x‖ = 1)
    (J : ℕ) (δ B : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hB : 0 ≤ B) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let G := jetKernelCanonicalIntegration g
    let s j := infraredScale D.shell j
    let hscale (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let Vj j := G.flowInput D.shell H V j
    let K := 3 * C.cS + C.C₁ * (C.CLoc * B) ^ 2 + C.CLoc * B
    JetFlowTheorem1StatementWithSampling C g D.shell H V J (B * δ) δ →
    (∀ j ≤ J + 1, ((H.localCoefficients j).magnitude : ℝ) ≤ B * δ) →
    ∀ j ≤ J + 1, ∀ (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ), κ ≤ C.κ → ρ ≤ C.ρ →
      (Vj j).normAt κ ρ (s j) ≤ ENNReal.ofReal (K * δ) ∧
      ∃ hfin : (Vj j).FiniteAt κ ρ (s j),
        ‖(Vj j).periodizedChart Γ phase hphase κ ρ (s j) hκ hρ (hscale j) hfin‖ ≤ K * δ := by
  intro G s hs Vj K hflow hlocal j hj κ ρ hκ hρ hκ_le hρ_le
  have hdecay : 0 ≤ jetFlowDecay ∧ jetFlowDecay < 1 := by
    unfold jetFlowDecay
    exact ⟨Real.rpow_nonneg (by norm_num) _, Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num) (by norm_num)⟩
  have hcS := C.cS_pos
  have hm₁ := C.mom₁_pos
  have hc₁ := C.c₁_pos
  have hcΓ := C.cΓ_pos
  have hCLoc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hC₁ : 0 ≤ C.C₁ := by
    unfold JetFlowConstants.C₁ JetFlowConstants.cR
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) hcS.le) (hm₁.le.trans (le_max_left _ _))))
      (div_nonneg hc₁.le hcΓ.le))
      (sub_nonneg.mpr hdecay.2.le)
  have hloc := JetKernel.localize_normAt_le D.shell.p C.κ C.ρ (s j) (hs j) (H.localCoefficients j)
  have hloc' : (JetKernel.localize D.shell.p (s j) (H.localCoefficients j)).normAt C.κ C.ρ (s j) ≤
      ENNReal.ofReal (C.CLoc * (B * δ)) :=
    hloc.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hlocal j hj) hCLoc))
  have hloc₀ : 0 ≤ C.CLoc * (B * δ) := mul_nonneg hCLoc (mul_nonneg hB hδ)
  have hir₀ : 0 ≤ jetFlowDecay ^ j * (3 * C.cS * δ) + C.C₁ * (C.CLoc * (B * δ)) ^ 2 :=
    add_nonneg (mul_nonneg (pow_nonneg hdecay.1 _) (by positivity))
      (mul_nonneg hC₁ (sq_nonneg _))
  have hir := hflow.1 j hj
  have hbound : (Vj j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (K * δ) := by
    refine ((JetKernel.add_normAt_le _ _ C.κ C.ρ (s j) (hs j).le).trans
      (add_le_add hloc' hir)).trans ?_
    rw [← ENNReal.ofReal_add hloc₀ hir₀]
    apply ENNReal.ofReal_le_ofReal
    have hfirst := mul_le_mul_of_nonneg_right
      (pow_le_one₀ hdecay.1 hdecay.2.le (n := j)) (show 0 ≤ 3 * C.cS * δ by
        positivity)
    have hsecond : C.C₁ * (C.CLoc * (B * δ)) ^ 2 ≤ (C.C₁ * (C.CLoc * B) ^ 2) * δ := by
      calc
        _ = (C.C₁ * (C.CLoc * B) ^ 2) * δ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)])
          (mul_nonneg hC₁ (sq_nonneg _))
    dsimp only [K]
    linarith only [hfirst, hsecond,
      show C.CLoc * (B * δ) = C.CLoc * B * δ by ring,
      show (3 * C.cS + C.C₁ * (C.CLoc * B) ^ 2 + C.CLoc * B) * δ =
        3 * C.cS * δ + (C.C₁ * (C.CLoc * B) ^ 2) * δ + C.CLoc * B * δ by ring]
  have hdegreeWeight : (Vj j).normAt C.κ ρ (s j) ≤ (Vj j).normAt C.κ C.ρ (s j) := by
    unfold JetKernel.normAt
    refine ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_right ?_ bot_le
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hρ_le _) (Real.rpow_nonneg (hs j).le _)
  have hweak : (Vj j).normAt κ ρ (s j) ≤ ENNReal.ofReal (K * δ) :=
    ((Vj j).normAt_le_of_spatialWeight_le (hs j).le hκ_le).trans (hdegreeWeight.trans hbound)
  have hfin : (Vj j).FiniteAt κ ρ (s j) := hweak.trans_lt ENNReal.ofReal_lt_top
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg hC₁ (sq_nonneg _)))
      (mul_nonneg hCLoc hB)
  refine ⟨hweak, hfin, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hδ)).mp ?_⟩
  exact ((Vj j).periodizedChart_norm_le Γ phase hphase κ ρ (s j)
    hκ hρ (hs j) hfin).2.trans hweak

end TiltedIsing.Impl.Transfer
