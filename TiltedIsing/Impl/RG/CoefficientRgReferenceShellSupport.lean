-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalSupport
import TiltedIsing.Impl.RG.JetKernelFlowMajorant
import TiltedIsing.Impl.RG.JetKernelTreeSeriesAlgebra
import Mathlib.Tactic

/-! # Momentum conservation after the full canonical shell integration -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Exact support passes through the full signed reference Gaussian
step. The primitive norm majorant justifies summation over both
canonical contraction data and endpoint count. The carry, self
contractions and all branching factorials stay in the actual step
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem sourceRGGaussianStep_reference_exactMomentumSupport_of_shellControl
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ (infraredScale D.shell j) c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (K : JetKernel D.shell.p) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hK : K.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x)
    (hExact : K.ExactMomentumSupport (jetEnlargedSamplingRadius D j)) :
    (sourceRGGaussianStep D (criticalComplexShells D z true) j K).ExactMomentumSupport
      (jetEnlargedSamplingRadius D j) := by
  let g := criticalComplexShells D z true
  let G := sourceRGIntegration D g
  let s := infraredScale D.shell j
  let R := jetEnlargedSamplingRadius D j
  let A (a : G.selfDatum j) := G.self j a K
  let B (r : ℕ) (a : G.branchingDatum j (r + 2)) :=
    (G.branching j (r + 2) a (fun _ => K)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)
  have hs := S.scale_pos
  have hKf : K.FiniteAt κ ρ s := hK.trans_lt ENNReal.ofReal_lt_top
  have hA : G.OneStepEstimate j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant 0 1 :=
    S.oneStepEstimate ρ 0 1 hρ (by norm_num)
  have hunit (V : JetKernel D.shell.p) : V.normalize 1 = V := by
    apply JetKernel.ext_value
    funext n a y
    simp [JetKernel.normalize]
  have hpre (V : JetKernel D.shell.p) : V.normAt κ ρ (s / 2) ≤ V.pretrimNorm κ ρ s :=
    V.normAt_half_le_pretrimNorm κ ρ s hκ.le hs.le
  have hKhalf : K.FiniteAt κ ρ (s / 2) :=
    ((hpre K).trans (K.pretrimNorm_le_twice_normAt κ ρ s hρ hs)).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hKf)
  have hAf : (∑' a, (A a).normAt κ ρ (s / 2)) < ⊤ := by
    have hb := (hA (by simp) hreserve).2 K
    simp only [hunit] at hb
    exact ((ENNReal.tsum_le_tsum (fun a => hpre (A a))).trans hb).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKf)
  have hBf : (∑' r, ∑' a, (B r a).normAt κ ρ (s / 2)) < ⊤ := by
    have hb := G.branchingDatumSeries_bound_of_oneStepNormEstimate j κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant 0 1 hA (by simp) hreserve K x hx hK
      (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
    simp only [hunit] at hb
    exact (ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun a => hpre (B r a)).trans_lt
      (hb.trans_lt ENNReal.ofReal_lt_top)
  have hAs (a : G.selfDatum j) : (A a).ExactMomentumSupport R :=
    JetKernel.oneStepColorContraction_reference_exactMomentumSupport D z j hz
      (JetKernelOneStepCanonicalSelfIndex.datum a) (fun _ => K) S hκ hρ (fun _ => hKf)
      (fun _ => hExact)
  have hBs (r : ℕ) (a : G.branchingDatum j (r + 2)) : (B r a).ExactMomentumSupport R :=
    (JetKernel.oneStepColorContraction_reference_exactMomentumSupport D z j hz
      a (fun _ => K) S hκ hρ (fun _ => hKf) (fun _ => hExact)).smul _
  have hB' : (∑' r, (JetKernel.tsum (B r)).normAt κ ρ (s / 2)) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun r => JetKernel.tsum_normAt_le (B r) κ ρ (s / 2))).trans_lt hBf
  have hAf' : (JetKernel.tsum A).FiniteAt κ ρ (s / 2) :=
    (JetKernel.tsum_normAt_le A κ ρ (s / 2)).trans_lt hAf
  have hBf' : (JetKernel.tsum (fun r => JetKernel.tsum (B r))).FiniteAt κ ρ (s / 2) :=
    (JetKernel.tsum_normAt_le _ κ ρ (s / 2)).trans_lt hB'
  have hAS := JetKernel.ExactMomentumSupport.tsum_of_sum_normAt_lt_top A hκ.le hρ
    (half_pos hs) hAs hAf
  have hBS (r : ℕ) := JetKernel.ExactMomentumSupport.tsum_of_sum_normAt_lt_top (B r)
    hκ.le hρ (half_pos hs) (hBs r) ((ENNReal.le_tsum (f := fun r =>
      ∑' a, (B r a).normAt κ ρ (s / 2)) r).trans_lt hBf)
  have hbranch := JetKernel.ExactMomentumSupport.tsum_of_sum_normAt_lt_top
    (fun r => JetKernel.tsum (B r)) hκ.le hρ (half_pos hs) hBS hB'
  exact (hExact.add hAS hKhalf hAf' hκ.le hρ (half_pos hs)).add hbranch
    (hKhalf.add hAf' (half_pos hs).le) hBf' hκ.le hρ (half_pos hs)

end TiltedIsing.Impl.RG
