-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDerivative

/-! # The one-step local equation on the physical source flow -/

public section

namespace TiltedIsing.Impl.RG

/-- Analytic inputs for projecting the differentiated physical source step
to its four local bilinear components (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
structure CoefficientRgPhysicalSourceReadoutInputs
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) : Prop where
  differentiable : ∀ (j n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
    DifferentiableAt ℂ
      (fun t : ℂ => sourceRGSourceFieldDifference D shells H V₀ δ₀ j (t • a) n α x) 0
  contractedDerivative : ∀ j,
    CoefficientRgPhysicalSourceContractedDerivative D shells H V₀ δ₀ a j
  sourceSummable : ∀ j w w',
    Summable fun x : Fin 2 → ℤ × ℤ =>
      sourceRGRawOneSource (sourceRGSourceFieldDifference D shells H V₀ δ₀ j) a 2
        ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] x
  markedSummable : ∀ j w w',
    Summable fun x : Fin 2 → ℤ × ℤ =>
      sourceRGRawMarkedContraction (sourceRGPairing D shells j)
        (sourceRGSourceFreeInput D shells H V₀ j).value
        (sourceRGRawOneSource (sourceRGSourceFieldDifference D shells H V₀ δ₀ j) a) 2
        ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] x

/-- On the physical one-source flow, the normalized local bilinear equation
contains the carry and the local projection of the marked contraction.
Its inverse factor is the prescribed causal field normalization
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgPhysicalSourceReadout_succ_of_inputs
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F)
    (h : CoefficientRgPhysicalSourceReadoutInputs D shells H V₀ δ₀ a)
    (j : ℕ) (w w' : Fin 2) :
    let K (k : ℕ) := sourceRGRawOneSource
      (sourceRGSourceFieldDifference D shells H V₀ δ₀ k) a
    let mark := sourceRGRawMarkedContraction (sourceRGPairing D shells j)
      (sourceRGSourceFreeInput D shells H V₀ j).value (K j)
    sourceRGRawBilinearReadout (K (j + 1)) w w' =
      (H.normalization j)⁻¹ *
        (sourceRGRawBilinearReadout (K j) w w' + sourceRGRawBilinearReadout mark w w') := by
  intro K mark
  have hstep : K (j + 1) =
      sourceRGRawNormalize (H.normalization j) (sourceRGRawAdd (K j) mark) :=
    sourceRGSourceFieldDifference_oneSource_succ_of_contractedDerivative
      D shells H V₀ δ₀ a j (h.differentiable j) (h.contractedDerivative j)
  rw [hstep]
  simp only [sourceRGRawBilinearReadout, sourceRGRawNormalize, sourceRGRawAdd, Nat.reduceDiv,
    pow_one, tsum_mul_left]
  rw [(h.sourceSummable j w w').tsum_add (h.markedSummable j w w')]

/-! ## Statement

The family K is the derivative in the specified finite source direction
of the actual raw flow. The ordinary input in mark is the actual zero-source
action. The four components are projected by the zero-momentum bilinear
readout. The named Prop gives differentiation under contracted sums and
absolute convergence of both position sums. The conclusion is the
one-step local identity before the elimination of the running remainder.
-/

end TiltedIsing.Impl.RG
