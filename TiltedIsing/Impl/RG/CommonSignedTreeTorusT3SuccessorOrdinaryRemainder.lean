-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.JetKernelSamplingStepSplit
import TiltedIsing.Impl.RG.JetKernelFlowMajorant
import TiltedIsing.Impl.RG.JetKernelPretrimComparison
import TiltedIsing.Impl.RG.JetKernelTrimBound
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Irrelevant carry in the two physical ordinary preparations -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open scoped ENNReal

private theorem trimmedStep_norm_le
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (j : ℕ)
    (l : JetLocalCoefficients) (I : JetKernel D.shell.p) (ζ : ℂ)
    {κ ρ c₁ cΓ cR i x : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hcR : 0 ≤ cR) (hi : 0 ≤ i) (hx : 0 ≤ x)
    (hGram : 4*(Real.sqrt cΓ/ρ) ≤ 1/4)
    (hShell : SourceRGShellBounds D j κ c₁ cΓ (g j)) (hζ : ‖ζ-1‖ ≤ 1/96)
    (hI : I.IsIrrelevant) (hSmall : (c₁/cΓ)*x ≤ 1) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j+1)
    let U := (JetKernel.localize D.shell.p s l).add I
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    (∀ K : JetKernel D.shell.p, (K.trim D.shell (j+1)).normAt κ ρ t ≤
      ENNReal.ofReal cR * K.pretrimNorm κ ρ s) →
    I.normAt κ ρ s ≤ ENNReal.ofReal i → U.normAt κ ρ s ≤ ENNReal.ofReal x →
    ((((sourceRGGaussianStep D g j U).normalize ζ).trim D.shell (j+1)).normAt κ ρ t) ≤
      ENNReal.ofReal (((2 : ℝ)^(-(15/16 : ℝ)) +
        4*cR*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2)*i + 2*cR*(c₁/cΓ)*x^2) := by
  intro s t U sampler
  let _ : JetSamplingKernel := sampler
  intro hTrim hIn hU
  obtain ⟨P⟩ := hShell.1.2
  let pairs := fun k => sourceRGShellPairing D (g k)
  let G := jetKernelCanonicalIntegration pairs
  let S := (G.selfPart j U).normalize ζ
  let B := (G.branchingPart j U).normalize ζ
  let a := 4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2
  let b := 2*(c₁/cΓ)*x^2
  let q : ℝ := (2 : ℝ)^(-(15/16 : ℝ))
  have ht : t = s/2 := infraredScale_succ D.shell j
  have hs := P.scale_pos
  have hlam : 0 ≤ c₁/cΓ := div_nonneg P.line_pos.le P.gram_pos.le
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hReserve : (2*‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 := by
    linarith only [jetSharp_normalization_reserve ζ hζ, hGram]
  have hA : G.OneStepEstimate j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant (1/96) ζ :=
    P.oneStepEstimate ρ (1/96) ζ hρ le_rfl
  have hCarry := (hI.carry_bound ζ hζ κ ρ s hκ.le hρ.le hs).trans
    (mul_le_mul_right hIn (ENNReal.ofReal q))
  have hSelf (K : JetKernel D.shell.p) :
      ((G.selfPart j K).normalize ζ).pretrimNorm κ ρ s ≤
        ENNReal.ofReal a * K.normAt κ ρ s :=
    G.selfPart_pretrimNorm_le_of_oneStepNormEstimate j κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant (1/96) ζ hA hζ hReserve K
  have hBranch : B.pretrimNorm κ ρ s ≤ ENNReal.ofReal b :=
    G.branchingPart_quadratic_bound_of_oneStepNormEstimate j κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant (1/96) ζ hA hζ hReserve U x hx hU hlam hSmall
  have hIf : (I.normalize ζ).FiniteAt κ ρ (s/2) :=
    hCarry.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hSf : S.FiniteAt κ ρ (s/2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le
      (((hSelf U).trans (mul_le_mul_right hU _)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have hBf : B.FiniteAt κ ρ (s/2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le
      (hBranch.trans_lt ENNReal.ofReal_lt_top)
  have hd : JetSamplingKernel.Valid D.shell (j+1) := jetF54SamplingKernel_valid D (j+1)
  let S' := (G.selfPart j I).normalize ζ
  have hSplit : (((G.integration j U).normalize ζ).trim D.shell (j+1)) =
      ((I.normalize ζ).add (S'.trim D.shell (j+1))).add (B.trim D.shell (j+1)) :=
    jetCanonical_trimmed_integration_split pairs D.shell j s l I ζ κ ρ
      hI hκ hρ hs hd hIf hSf hBf
  change (((G.integration j U).normalize ζ).trim D.shell (j+1)).normAt κ ρ t ≤ _
  rw [hSplit]
  have ht₀ : 0 ≤ t := ht.symm ▸ (half_pos hs).le
  have hCarry' : (I.normalize ζ).normAt κ ρ t ≤ ENNReal.ofReal q * ENNReal.ofReal i :=
    ht.symm ▸ hCarry
  have hSelf' : (S'.trim D.shell (j+1)).normAt κ ρ t ≤
      ENNReal.ofReal cR * (ENNReal.ofReal a * ENNReal.ofReal i) :=
    (hTrim S').trans (mul_le_mul_right ((hSelf I).trans (mul_le_mul_right hIn _)) _)
  have hBranch' : (B.trim D.shell (j+1)).normAt κ ρ t ≤ ENNReal.ofReal cR * ENNReal.ofReal b :=
    (hTrim B).trans (mul_le_mul_right hBranch _)
  calc
    _ ≤ (I.normalize ζ).normAt κ ρ t + (S'.trim D.shell (j+1)).normAt κ ρ t +
        (B.trim D.shell (j+1)).normAt κ ρ t :=
      (JetKernel.add_normAt_le _ _ κ ρ t ht₀).trans
        (add_le_add (JetKernel.add_normAt_le _ _ κ ρ t ht₀) le_rfl)
    _ ≤ _ := by
      refine (add_le_add (add_le_add hCarry' hSelf') hBranch').trans ?_
      rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hcR,
        ← ENNReal.ofReal_mul hcR, ← ENNReal.ofReal_add (mul_nonneg hq hi)
          (mul_nonneg hcR (mul_nonneg ha hi)),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hcR hb)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [q, a, b]
      ring_nf
      rfl

/-- At any positive depth the native and sampled remainders satisfy the
same sharp ordinary recurrence. Only the contracted terms pay the 
trim constant. The local self-contraction drops out of each remainder,
so the linear term depends only on the incoming irrelevant size. -/
theorem physicalT3_ordinaryRemainders_succ_of_shellBounds :
    ∃ κCap > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κCap →
    ∃ cR > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
      (j : ℕ) {ρ c₁ cΓ i x : ℝ}, 0 < j → 0 < ρ → 0 ≤ i → 0 ≤ x →
      4*(Real.sqrt cΓ/ρ) ≤ 1/4 → (c₁/cΓ)*x ≤ 1 →
      let D := physicalNativeShellChart A
      let g := PhysicalT2BulkHistory.shells A V
      let H := PhysicalT2BulkHistory.prescription A V
      let s := infraredScale D.shell
      let N := PhysicalT2BulkHistory.normalized A V
      let S := coefficientRgSampledIntegratedKernel D g H V
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      SourceRGShellBounds D j κ c₁ cΓ (g j) → ‖H.normalization j - 1‖ ≤ 1/96 →
      ((N j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal i →
      ((S j).trim D.shell j).normAt κ ρ (s j) ≤ ENNReal.ofReal i →
      (PhysicalT2BulkHistory.input A V j).normAt κ ρ (s j) ≤ ENNReal.ofReal x →
      (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ (s j) ≤ ENNReal.ofReal x →
      let M := ENNReal.ofReal (((2 : ℝ)^(-(15/16 : ℝ)) +
        4*cR*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2)*i + 2*cR*(c₁/cΓ)*x^2)
      ((N (j+1)).trim D.shell (j+1)).normAt κ ρ (s (j+1)) ≤ M ∧
      ((S (j+1)).trim D.shell (j+1)).normAt κ ρ (s (j+1)) ≤ M := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨cS, κCap, hcS, hκCap, hTrim⟩ := JetKernel.trim_normAt_le
  refine ⟨κCap, hκCap, ?_⟩
  intro κ hκ hκCap
  obtain ⟨m₁, m₂, hm₁, hm₂, hTrim⟩ := hTrim κ hκ hκCap
  let cR := 6*cS*max m₁ m₂
  have hcR : 0 < cR := by
    have hm : 1 ≤ max m₁ m₂ := hm₁.trans (le_max_left _ _)
    dsimp [cR]
    positivity
  refine ⟨cR, hcR, ?_⟩
  intro A V j ρ c₁ cΓ i x hj hρ hi hx hGram hSmall D g H s N S sampler
  let _ : JetSamplingKernel := sampler
  intro hShell hζ hN hS hNative hSampled M
  have hTrim' (K : JetKernel D.shell.p) :
      (K.trim D.shell (j+1)).normAt κ ρ (s (j+1)) ≤
        ENNReal.ofReal cR * K.pretrimNorm κ ρ (s j) := by
    rw [← coefficientRgReferenceSampler_trim D K (j+1)]
    exact hTrim D.shell j (coefficientRgReferenceSampler_valid D (j+1)) ρ _ K
  have hInput : PhysicalT2BulkHistory.input A V j =
      (JetKernel.localize D.shell.p (s j) (H.localCoefficients j)).add
        ((N j).trim D.shell j) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact PhysicalT2BulkHistory.input_succ A V k
  have hSampledInput : sourceRGSampledSourceFreeInput D g H V j =
      (JetKernel.localize D.shell.p (s j) (H.localCoefficients j)).add
        ((S j).trim D.shell j) :=
    sourceRGSampledSourceFreeInput_eq_add_trim D g H V j
  have estimate (I : JetKernel D.shell.p) (hI : I.IsIrrelevant)
      (hNorm : I.normAt κ ρ (s j) ≤ ENNReal.ofReal i)
      (hInputNorm : ((JetKernel.localize D.shell.p (s j) (H.localCoefficients j)).add I).normAt
        κ ρ (s j) ≤ ENNReal.ofReal x) :=
    trimmedStep_norm_le D g j (H.localCoefficients j) I (H.normalization j)
      hκ hρ hcR.le hi hx hGram hShell hζ hI hSmall hTrim' hNorm hInputNorm
  constructor
  · change (((PhysicalT2BulkHistory.raw A V j).normalize (H.normalization j)).trim
        D.shell (j+1)).normAt κ ρ (s (j+1)) ≤ M
    rw [PhysicalT2BulkHistory.raw_eq, hInput]
    exact estimate _ ((N j).trim_isIrrelevant D.shell j) hN (hInput ▸ hNative)
  · change (((sourceRGGaussianStep D g j (sourceRGSampledSourceFreeInput D g H V j)).normalize
        (H.normalization j)).trim D.shell (j+1)).normAt κ ρ (s (j+1)) ≤ M
    rw [hSampledInput]
    exact estimate _ ((S j).trim_isIrrelevant D.shell j) hS (hSampledInput ▸ hSampled)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
