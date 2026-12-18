-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.JetKernelSharpRecurrence
import TiltedIsing.Impl.RG.JetKernelTrimAdd
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import Mathlib.Tactic

/-! # The outgoing norm of an independently obtained physical trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The ordinary sharp step applies to an irrelevant kernel already
obtained from the physical history. The local input is discarded from
the trimmed carry and trimmed unary term by exact identities. This
lets the original and sampled histories use the same degree reserve
(Lemma 5.20 [`lem:running-curvature`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_trimStep_of_shellControl
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (j : ℕ)
    (I : JetKernel D.shell.p) (hI : I.IsIrrelevant) (L : JetLocalCoefficients) (ζ : ℂ)
    {κ ρ c₁ cΓ ε cR i x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hcR : 0 ≤ cR) (hi : 0 ≤ i) (hx : 0 ≤ x)
    (hShell : SourceRGShellBounds D j κ c₁ cΓ (g j)) (hε : ε ≤ 1/96) (hζ : ‖ζ-1‖ ≤ ε)
    (hGram : (2 * ‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1) :
    let t := infraredScale D.shell j
    let V := (JetKernel.localize D.shell.p t L).add I
    let G := sourceRGIntegration D g
    let W := (G.integration j V).normalize ζ
    letI sampler : JetSamplingKernel := jetF54SamplingKernel D
    (∀ U : JetKernel D.shell.p, (U.trim D.shell (j+1)).normAt κ ρ (t/2) ≤
      ENNReal.ofReal cR * U.pretrimNorm κ ρ t) →
    I.normAt κ ρ t ≤ ENNReal.ofReal i → V.normAt κ ρ t ≤ ENNReal.ofReal x →
    (c₁/cΓ)*x ≤ 1 →
    (W.trim D.shell (j+1)).normAt κ ρ (t/2) ≤
      ENNReal.ofReal (((2 : ℝ)^(-(15/16 : ℝ)) +
        4*cR*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2)*i + 2*cR*(c₁/cΓ)*x^2) := by
  intro t V G W htrim hIn hV hSmall
  letI localSampler : JetSamplingKernel := jetF54SamplingKernel D
  let J := JetKernel.localize D.shell.p t L
  let S := (G.selfPart j V).normalize ζ
  let B := (G.branchingPart j V).normalize ζ
  obtain ⟨P⟩ := hShell.1.2
  have ht := P.scale_pos
  have hlam := div_nonneg P.line_pos.le P.gram_pos.le
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hstep := P.oneStepEstimate ρ ε ζ hρ hε
  have hCar := (hI.carry_bound ζ (hζ.trans hε) κ ρ t hκ.le hρ.le ht).trans
    (mul_le_mul_right hIn _)
  have hCarF : (I.normalize ζ).FiniteAt κ ρ (t/2) :=
    hCar.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hJf := JetKernel.normalize_localize_finiteAt D.shell.p t L ζ κ ρ (t/2)
  have hSf : S.FiniteAt κ ρ (t/2) := by
    apply JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le ht.le
    exact ((G.selfPart_pretrimNorm_le_of_oneStepNormEstimate j κ ρ t c₁ cΓ
      jetKernelOneStepSelfConstant ε ζ hstep hζ hGram V).trans
      (mul_le_mul_right hV _)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hB := G.branchingPart_quadratic_bound_of_oneStepNormEstimate j κ ρ t c₁ cΓ
    jetKernelOneStepSelfConstant ε ζ hstep hζ hGram V x hx hV hlam hSmall
  have hBf : B.FiniteAt κ ρ (t/2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le ht.le (hB.trans_lt ENNReal.ofReal_lt_top)
  have hadd {K U : JetKernel D.shell.p} (hK : K.FiniteAt κ ρ (t/2))
      (hU : U.FiniteAt κ ρ (t/2)) : (K.add U).FiniteAt κ ρ (t/2) :=
    (K.add_normAt_le U κ ρ (t/2) (half_pos ht).le).trans_lt (ENNReal.add_lt_top.mpr ⟨hK,hU⟩)
  have hv : JetSamplingKernel.Valid D.shell (j+1) := jetF54SamplingKernel_valid D (j+1)
  have hOut : W.trim D.shell (j+1) =
      ((I.normalize ζ).add (S.trim D.shell (j+1))).add (B.trim D.shell (j+1)) := by
    change ((((J.add I).add (G.selfPart j V)).add (G.branchingPart j V)).normalize ζ).trim
      D.shell (j+1) = _
    rw [JetKernel.normalize_add, JetKernel.normalize_add, JetKernel.normalize_add]
    rw [JetKernel.trim_add_of_finiteAt (hadd (hadd hJf hCarF) hSf) hBf hκ hρ (half_pos ht) _ _ hv,
      JetKernel.trim_add_of_finiteAt (hadd hJf hCarF) hSf hκ hρ (half_pos ht) _ _ hv,
      JetKernel.trim_add_of_finiteAt hJf hCarF hκ hρ (half_pos ht) _ _ hv,
      JetKernel.trim_normalize_localize, (hI.normalize ζ).trim_eq]
    congr 2
    apply JetKernel.ext_value
    funext n a y
    exact zero_add _
  have hS : (S.trim D.shell (j+1)).normAt κ ρ (t/2) ≤
      ENNReal.ofReal cR * (ENNReal.ofReal (4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2) *
        ENNReal.ofReal i) := by
    have hDiscard : (S.trim D.shell (j+1)) =
        (((G.selfPart j I).normalize ζ).trim D.shell (j+1)) :=
      jetCanonicalSelfPart_trim_add_local (fun k => sourceRGShellPairing D (g k))
        j t L I ζ D.shell (j+1)
    rw [hDiscard]
    exact (htrim _).trans (mul_le_mul_right ((G.selfPart_pretrimNorm_le_of_oneStepNormEstimate
      j κ ρ t c₁ cΓ jetKernelOneStepSelfConstant ε ζ hstep hζ hGram I).trans
      (mul_le_mul_right hIn _)) _)
  rw [hOut]
  apply le_trans (JetKernel.add_normAt_le _ _ κ ρ _ (half_pos ht).le)
  apply le_trans (add_le_add (JetKernel.add_normAt_le _ _ κ ρ _ (half_pos ht).le) le_rfl)
  apply le_trans (add_le_add (add_le_add hCar hS) ((htrim B).trans (mul_le_mul_right hB _)))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2),
    ← ENNReal.ofReal_mul hcR, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)^(-(15/16 : ℝ))),
    ← ENNReal.ofReal_mul hcR, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl

end TiltedIsing.Impl.RG.Packet3
