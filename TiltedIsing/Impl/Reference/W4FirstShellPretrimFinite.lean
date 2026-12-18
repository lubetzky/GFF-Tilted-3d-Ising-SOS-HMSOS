-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSharpCanonical
public import TiltedIsing.Impl.Reference.W4BulkOneNorm
import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import TiltedIsing.Impl.RG.JetKernelPretrimComparison
import Mathlib.Tactic

/-! # Finiteness of the pre-trim canonical integration output at the half scale

The proof of `jetCanonicalIrrelevant_step_of_oneStepNormEstimate` ( sharp recurrence)
shows that the normalized pre-trim integration output is finite at the half scale, term by term
(carry, self part, branching part); only the trimmed norm is exported. This file exports the
finiteness of the pre-trim output itself (for an arbitrary normalization `ζ` near one), and
applies it to the actual `bulk` at shell zero: the three finiteness hypotheses of the first
shell (the integration output, its normalization and its trim). -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- **Pre-trim finiteness at the half scale.** Under the hypotheses of the sharp recurrence
(without the trimming estimate), the normalization by any `ζ` with `‖ζ - 1‖ ≤ ε` of the canonical
integration output of the flow input at shell `h` is finite at the half scale. Adapted copy of
the first half of `jetCanonicalIrrelevant_step_of_oneStepNormEstimate`
(the sharp recurrence, `JetKernelSharpRecurrence`). -/
theorem canonicalIntegration_normalize_finiteAt_half
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p)
    (h : ℕ) (κ ρ c₁ cΓ Cs ε i x : ℝ) (ζ : ℂ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hlam : 0 ≤ c₁ / cΓ)
    (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hA : (jetKernelCanonicalIntegration g).OneStepEstimate h κ ρ
      (infraredScale D h) c₁ cΓ Cs ε ζ)
    (hi : ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ h).normAt κ ρ
      (infraredScale D h) ≤ ENNReal.ofReal i)
    (hV : ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).normAt κ ρ
      (infraredScale D h) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * x ≤ 1) (hx0 : 0 ≤ x) :
    (((jetKernelCanonicalIntegration g).integration h
      ((jetKernelCanonicalIntegration g).flowInput D H V₀ h)).normalize ζ).FiniteAt κ ρ
        (infraredScale D h / 2) := by
  let G := jetKernelCanonicalIntegration g
  let s := infraredScale D h
  let I := G.irrelevantFlow D H V₀ h
  let L := JetKernel.localize p s (H.localCoefficients h)
  let V := G.flowInput D H V₀ h
  let S := (G.selfPart h V).normalize ζ
  let B := (G.branchingPart h V).normalize ζ
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hI : I.IsIrrelevant := G.irrelevantFlow_isIrrelevant D H V₀ h
  have hcarry := (hI.carry_bound ζ (hζ.trans (hε.trans (by norm_num))) κ ρ s hκ.le hρ.le hs).trans
    (mul_le_mul_right hi _)
  have hIf : (I.normalize ζ).FiniteAt κ ρ (s / 2) :=
    lt_of_le_of_lt hcarry (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hS := G.selfPart_pretrimNorm_le_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
    hA hζ hreserve V
  have hSf : S.FiniteAt κ ρ (s / 2) := by
    apply JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le
    exact lt_of_le_of_lt (hS.trans (mul_le_mul_right hV _))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hB := G.branchingPart_quadratic_bound_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
    hA hζ hreserve V x hx0 hV hlam hsmall
  have hBf : B.FiniteAt κ ρ (s / 2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le
      (lt_of_le_of_lt hB ENNReal.ofReal_lt_top)
  have hLf := JetKernel.normalize_localize_finiteAt p s (H.localCoefficients h) ζ κ ρ (s / 2)
  have hadd {K J : JetKernel p} (hK : K.FiniteAt κ ρ (s / 2))
      (hJ : J.FiniteAt κ ρ (s / 2)) : (K.add J).FiniteAt κ ρ (s / 2) :=
    lt_of_le_of_lt (K.add_normAt_le J κ ρ (s / 2) (by positivity)) (ENNReal.add_lt_top.mpr ⟨hK,hJ⟩)
  change ((((L.add I).add (G.selfPart h V)).add (G.branchingPart h V)).normalize ζ).FiniteAt κ ρ
    (s / 2)
  rw [JetKernel.normalize_add, JetKernel.normalize_add, JetKernel.normalize_add]
  exact hadd (hadd (hadd hLf hIf) hSf) hBf

open Filter MeasureTheory Set in
/-- **The three finiteness hypotheses of the first shell, for the actual `bulk`.**  Under the
hypotheses of `bulk_one_normAt_le_of_step` (without the local quartic bound), the canonical
integration output `K` of `bulk` at shell zero, its normalization by the first-shell divisor
and the Taylor trim of the latter are finite at the scale of shell one, at the spatial exponent
`κ` and the degree weight `ρ` of the shell-zero estimate.  The constant `c` is that of
`jetCanonicalIrrelevant_step`, fixed before all data. -/
theorem bulkZero_integration_finiteAt_one :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
    ∀ (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ)
      (ρ c₁ cΓ i x : ℝ), 0 < ρ → 0 < c₁ → 0 < cΓ → 0 ≤ i → 0 ≤ x →
      ‖packet7C3SelectedNativeRatios G g 1‖ ≤ 1 / 96 →
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
      Nonempty (JetKernelTreeShellControl (sourceRGShellPairing G
        (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true 0))
        κ (infraredScale G.shell 0) c₁ cΓ) →
      (packet7C3SampledOrdinarySeed G (ν g)
        (1 + packet7C3SelectedNativeRatios G g 0)).normAt κ ρ (infraredScale G.shell 0) ≤
          ENNReal.ofReal i →
      (bulk G ν g 0).normAt κ ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal x →
      c₁ / cΓ * x ≤ 1 →
      letI : JetSamplingKernel := jetF54SamplingKernel G
      let K := (sourceRGIntegration G (criticalComplexShells G
        (packet7C3SelectedNativeRatios G g) true)).integration 0 (bulk G ν g 0)
      let ζ := nativeDivisor G g 1
      K.FiniteAt κ ρ (infraredScale G.shell 1) ∧
        (K.normalize ζ).FiniteAt κ ρ (infraredScale G.shell 1) ∧
        ((K.normalize ζ).trim G.shell 1).FiniteAt κ ρ (infraredScale G.shell 1) := by
  classical
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨c, hc, hstep⟩ := jetCanonicalIrrelevant_step
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨cR, hcR, hstep⟩ := hstep κ hκ hκc
  intro G ν g ρ c₁ cΓ i x hρ hc₁ hcΓ hi0 hx hz1 hreserve S hseed hV0 hsmall
  let z := packet7C3SelectedNativeRatios G g
  let shells := criticalComplexShells G z true
  let A := sourceRGIntegration G shells
  let H := packet7C3NativeOrdinaryHistory G g
  let V₀ := packet7C3SampledOrdinarySeed G (ν g) (1 + z 0)
  have hirr := packet7C3SampledOrdinarySeed_isIrrelevant G (ν g) (1 + z 0)
  have hH : H.normalization 0 = 1 + z 1 := rfl
  have hζ : ‖H.normalization 0 - 1‖ ≤ 1 / 96 := by
    rw [hH, add_sub_cancel_left]
    exact hz1
  have hX0 : (A.flowInput G.shell H V₀ 0).normAt κ ρ (infraredScale G.shell 0) ≤
      ENNReal.ofReal x := by
    rw [← bulk_eq_flowInput_reference]
    exact hV0
  have hbulk : bulk G ν g 0 = A.flowInput G.shell H V₀ 0 := bulk_eq_flowInput_reference G ν g 0
  obtain ⟨T⟩ := S
  letI := T.normedGroup
  letI := T.innerSpace
  have hs : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  have hε : (1 / 96 : ℝ) ≤ 1 / 96 := le_rfl
  -- the one-step estimate at any divisor near one
  have hEst (ζ : ℂ) : (jetKernelCanonicalIntegration (fun k => sourceRGShellPairing G (shells k))).OneStepEstimate
      0 κ ρ (infraredScale G.shell 0) c₁ cΓ jetKernelOneStepSelfConstant (1 / 96) ζ :=
    jetKernelCanonicalIntegration_oneStepEstimate (fun k => sourceRGShellPairing G (shells k)) 0
      T.left T.right κ ρ (infraredScale G.shell 0) c₁ cΓ (1 / 96) ζ hρ hκ.le hs hc₁ hcΓ hε
      T.gram T.left_bound T.right_bound T.line_summable T.line_bound
  have hI0 : (A.irrelevantFlow G.shell H V₀ 0).normAt κ ρ (infraredScale G.shell 0) ≤
      ENNReal.ofReal i := by
    change (V₀.trim G.shell 0).normAt κ ρ (infraredScale G.shell 0) ≤ _
    rw [JetKernel.IsIrrelevant.trim_eq hirr]
    exact hseed
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg hc₁.le hcΓ.le
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact zero_le_one.trans h
  have hsc : infraredScale G.shell 1 = infraredScale G.shell 0 / 2 := infraredScale_succ G.shell 0
  have hfin (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
      (hres : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) :
      ((A.integration 0 (A.flowInput G.shell H V₀ 0)).normalize ζ).FiniteAt κ ρ
        (infraredScale G.shell 1) := by
    rw [hsc]
    exact canonicalIntegration_normalize_finiteAt_half
      (fun k => sourceRGShellPairing G (shells k)) G.shell H V₀ 0 κ ρ c₁ cΓ
      jetKernelOneStepSelfConstant (1 / 96) i x ζ hκ hρ hlam le_rfl hζ hres (hEst ζ) hI0 hX0
      hsmall hx
  have hK1 : (A.integration 0 (A.flowInput G.shell H V₀ 0)).FiniteAt κ ρ (infraredScale G.shell 1) := by
    have h := hfin 1 (by simp) (by simpa using hreserve 1 (by simp))
    have hn : ∀ K : JetKernel G.shell.p, K.normalize 1 = K := by
      intro K
      apply JetKernel.ext_value
      funext n a x
      simp [JetKernel.normalize]
    rwa [hn] at h
  have hζ1 : nativeDivisor G g 1 = H.normalization 0 := by
    rw [nativeDivisor_eq_one_add_stepRatio]; rfl
  have hN := hfin (H.normalization 0) hζ (hreserve _ hζ)
  have hI1 := hstep G.shell.p T.gramSpace (fun k => sourceRGShellPairing G (shells k)) G.shell H V₀ 0
    ρ c₁ cΓ (1 / 96) i x hρ hc₁ hcΓ hi0 hx (coefficientRgReferenceSampler_valid G (0 + 1)) le_rfl hζ
    (by rw [hH]; exact hreserve _ (by rw [add_sub_cancel_left]; exact hz1))
    ⟨T.left, T.right, T.gram, T.left_bound, T.right_bound, T.line_summable, T.line_bound⟩
    hI0 hX0 hsmall
  rw [hbulk, hζ1]
  refine ⟨hK1, hN, ?_⟩
  rw [← coefficientRgReferenceSampler_trim]
  have hlt := hI1.trans_lt ENNReal.ofReal_lt_top
  rw [JetKernelIntegration.irrelevantFlow_succ] at hlt
  exact hlt

end TiltedIsing.Impl.Reference.Packet7R1
