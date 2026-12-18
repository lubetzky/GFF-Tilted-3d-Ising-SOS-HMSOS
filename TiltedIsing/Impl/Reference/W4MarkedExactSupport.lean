-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4FirstShellAnalyticData
public import TiltedIsing.Impl.Reference.W1MarkedMassRecurrence
public import TiltedIsing.Impl.Reference.C3SeededShellSupport
import TiltedIsing.Impl.RG.CoefficientRgReferenceShellSupport
import TiltedIsing.Impl.RG.CoefficientRgReferenceMomentumTrim
import Mathlib.Tactic

/-! # Exact momentum support of the marked flow

The marked flow is the derivative of the ordinary flow along the unit contact.  One differentiated
Gaussian step `J + sum_i markedTerm i` preserves exact momentum support on the carrier of the
current shell when the seed `J` and the ordinary input `V` have it, with the same norm majorant
that makes the ordinary step summable: each term is a contraction of a family of kernels, one slot
of which is `J` and the others `V`, and the sum is controlled by
`markedTerm_sum_normAt_lt_top_of_oneStepNormEstimate`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

/-- **One differentiated Gaussian step preserves exact momentum support.**  The marked step
`J + sum_i markedTerm i` of the canonical source integration has exact momentum support on the
carrier of shell `j` when `V` and `J` have it and both are finite at the shell scale with norm
bounds `x` and `m` below the smallness threshold of the one-step estimate. -/
theorem markedStep_exactMomentumSupport_of_shellControl
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {κ ρ c₁ cΓ x m : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ (infraredScale D.shell j) c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V J : JetKernel D.shell.p) (hx : 0 ≤ x) (hm : 0 ≤ m) (hsmall : c₁ / cΓ * x ≤ 1)
    (hV : V.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x)
    (hJ : J.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal m)
    (hVe : V.ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hJe : J.ExactMomentumSupport (jetEnlargedSamplingRadius D j)) :
    (J.add (JetKernel.tsum (markedTerm (sourceRGIntegration D (criticalComplexShells D z true)) j
      V J))).ExactMomentumSupport (jetEnlargedSamplingRadius D j) := by
  classical
  let A := sourceRGIntegration D (criticalComplexShells D z true)
  let s := infraredScale D.shell j
  have hs := S.scale_pos
  have hVf : V.FiniteAt κ ρ s := hV.trans_lt ENNReal.ofReal_lt_top
  have hJf : J.FiniteAt κ ρ s := hJ.trans_lt ENNReal.ofReal_lt_top
  have hA : A.OneStepEstimate j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant 0 1 :=
    S.oneStepEstimate ρ 0 1 hρ (by norm_num)
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hTerms := markedTerm_sum_normAt_lt_top_of_oneStepNormEstimate A j κ ρ s c₁ cΓ
    jetKernelOneStepSelfConstant 0 hA le_rfl hreserve hκ.le hρ hs V J x m hx hm hCs hV hJ
    (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
  have hMs (i : MarkIx A j) :
      (markedTerm A j V J i).ExactMomentumSupport (jetEnlargedSamplingRadius D j) := by
    cases i with
    | inl a =>
      exact JetKernel.oneStepColorContraction_reference_exactMomentumSupport D z j hz
        (JetKernelOneStepCanonicalSelfIndex.datum a) (fun _ => J) S hκ hρ (fun _ => hJf)
        (fun _ => hJe)
    | inr zz =>
      obtain ⟨t, a, i⟩ := zz
      exact (JetKernel.oneStepColorContraction_reference_exactMomentumSupport D z j hz a
        (fun v => if v = i then J else V) S hκ hρ
        (fun v => by split_ifs <;> assumption) (fun v => by split_ifs <;> assumption)).smul _
  have hT := JetKernel.ExactMomentumSupport.tsum_of_sum_normAt_lt_top
    (fun i => markedTerm A j V J i) hκ.le hρ (half_pos hs) hMs hTerms
  have hJpre : J.pretrimNorm κ ρ s < ⊤ :=
    (J.pretrimNorm_le_twice_normAt κ ρ s hρ hs).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (hJ.trans_lt ENNReal.ofReal_lt_top))
  have hJhalf : J.FiniteAt κ ρ (s / 2) :=
    lt_of_le_of_lt (J.normAt_half_le_pretrimNorm κ ρ s hκ.le hs.le) hJpre
  have hSeries : (JetKernel.tsum (fun i => markedTerm A j V J i)).FiniteAt κ ρ (s / 2) :=
    lt_of_le_of_lt (JetKernel.tsum_normAt_le (fun i => markedTerm A j V J i) κ ρ (s / 2)) hTerms
  exact hJe.add hT hJhalf hSeries hκ.le hρ (half_pos hs)

/-- **Exact momentum support of the marked flow at the next shell.**  The marked flow at shell
`k + 1` has exact momentum support on the carrier of shell `k` when the normalized marked flow at
shell `k` and the ordinary input `bulk` at shell `k` have it, with the norm bounds of the one-step
estimate (the marked analogue of one step of `bulk_exactMomentumSupport_one_of_shellBounds`). -/
theorem markedFlow_succ_exactMomentumSupport_of_shellControl
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p) (g : ℂ) (w : ℤˣ) (k : ℕ)
    {κ ρ c₁ cΓ x m : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hsmall : c₁ / cΓ * x ≤ 1)
    (hz : ‖packet7C3SelectedNativeRatios G g k‖ < 1)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hS : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing G (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true k))
      κ (infraredScale G.shell k) c₁ cΓ))
    (hVe : (bulk G ν g k).ExactMomentumSupport (jetEnlargedSamplingRadius G k))
    (hJe : (markedFlow G ν S g w k).ExactMomentumSupport (jetEnlargedSamplingRadius G k))
    (hV : (bulk G ν g k).normAt κ ρ (infraredScale G.shell k) ≤ ENNReal.ofReal x)
    (hJ : ((markedFlow G ν S g w k).normalize (nativeDivisor G g k)).normAt
      κ ρ (infraredScale G.shell k) ≤ ENNReal.ofReal m) :
    (markedFlow G ν S g w (k + 1)).ExactMomentumSupport (jetEnlargedSamplingRadius G k) := by
  obtain ⟨T⟩ := hS
  exact markedStep_exactMomentumSupport_of_shellControl G (packet7C3SelectedNativeRatios G g) k
    hz hκ hρ T hreserve (bulk G ν g k) ((markedFlow G ν S g w k).normalize (nativeDivisor G g k))
    hx hm hsmall hV hJ hVe (hJe.normalize _)

/-- **Exact momentum support of the marked flow at shell one.**  The marked analogue of
`bulk_exactMomentumSupport_one_of_shellBounds` and
`bulk_exactMomentumSupport_zero_of_shellBounds`: exact momentum support of the marked seed
`S g w` on the carrier of shell zero (the hypothesis `hIm`), the shell bounds and the norm caps at
shell zero, and exact momentum support of the ordinary input `bulk` at shell zero (from the
hypotheses `hI` of `bulk_exactMomentumSupport_zero_of_shellBounds`) give exact momentum support
of `markedFlow … 1` on the carrier of shell one. -/
theorem markedFlow_exactMomentumSupport_one_of_shellBounds
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p) (g : ℂ) (w : ℤˣ)
    {κ ρ c₁ cΓ x m : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hsmall : c₁ / cΓ * x ≤ 1)
    (hI : (packet7C3SampledOrdinarySeed G (ν g)
      (1 + packet7C3SelectedNativeRatios G g 0)).ExactMomentumSupport
        (jetEnlargedSamplingRadius G 0))
    (hIm : (S g w).ExactMomentumSupport (jetEnlargedSamplingRadius G 0))
    (hz : ‖packet7C3SelectedNativeRatios G g 0‖ < 1)
    (hreserve : ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hS : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing G (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true 0))
      κ (infraredScale G.shell 0) c₁ cΓ))
    (hV : (bulk G ν g 0).normAt κ ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal x)
    (hJ : ((S g w).normalize (nativeDivisor G g 0)).normAt
      κ ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal m) :
    (markedFlow G ν S g w 1).ExactMomentumSupport (jetEnlargedSamplingRadius G 1) := by
  have hB := bulk_exactMomentumSupport_zero_of_shellBounds G ν g hκ hρ hx hsmall hI hz hreserve hS
    hV
  exact (markedFlow_succ_exactMomentumSupport_of_shellControl G ν S g w 0 hκ hρ hx hm hsmall hz
    (by simpa using hreserve 1 (by simp)) hS hB hIm hV hJ).mono
    (coefficientRgReferenceEnlargedSamplingRadius_succ_lt G 0).le

end TiltedIsing.Impl.Reference.Packet7R1
