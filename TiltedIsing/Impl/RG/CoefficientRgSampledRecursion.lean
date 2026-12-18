-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceFlow
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
public import TiltedIsing.Impl.RG.JetKernelTreeRootReadout
public import TiltedIsing.Impl.RG.JetKernelTreeSampledPositive
import Mathlib.Tactic

/-! # Prescribed recursion for the coefficient RG -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The untrimmed sampled output represents the same shell normalization
as the physical recursion, with the sampled remainder used at the next
step. Both iterations start at the identical initial bulk interaction. -/
noncomputable def coefficientRgSampledIntegratedKernel
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) :
    ℕ → JetKernel D.shell.p :=
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  fun j => match j with
    | 0 => V₀
    | k + 1 => (sourceRGIntegration D shells).flowOutput D.shell H V₀ k

/-- The sampled input on which the marked and source-only contractions
act, with the same prescribed local jets and trim as the bulk flow
(§5.5.1 [`sec:bulk-sources`]). -/
noncomputable def sourceRGSampledSourceFreeInput (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (A : JetKernelPrescribedHistory)
    (V : JetKernel D.shell.p) (j : ℕ) : JetKernel D.shell.p :=
  letI : JetSamplingKernel := jetF54SamplingKernel D
  (sourceRGIntegration D g).flowInput D.shell A V j

/-- The next sampled action is obtained by integrating that same input. -/
theorem coefficientRgSampledIntegratedKernel_succ
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) :
    coefficientRgSampledIntegratedKernel D g A V (j + 1) =
      (sourceRGGaussianStep D g j (sourceRGSampledSourceFreeInput D g A V j)).normalize
        (A.normalization j) := rfl

/-- The input consists of its prescribed local coefficients and the 
trim of the untrimmed output at that scale. In particular, the trim
starts with the actual initial kernel. -/
theorem sourceRGSampledSourceFreeInput_eq_add_trim
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    sourceRGSampledSourceFreeInput D g H V j =
      (JetKernel.localize D.shell.p (infraredScale D.shell j) (H.localCoefficients j)).add
        ((coefficientRgSampledIntegratedKernel D g H V j).trim D.shell j) := by
  cases j <;> rfl

/-- The prescribed iteration's action before trimming, restricted to
the adapted physical momenta at scale `j`. -/
noncomputable def coefficientRgSampledIntegratedAction
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) : SourceRGAction D j :=
  Quotient.mk (sourceRGActionSetoid D j) (coefficientRgSampledIntegratedKernel D g A V j)

/-- The generated normalised beta of the prescribed iteration,
with engineering transport in the outer-chart units subtracted. -/
noncomputable def sourceRGSampledGeneratedBeta
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) : JetLocalCoefficients :=
  (coefficientRgSampledIntegratedAction D g A V (j + 1)).betaIncrement
    (sourceRGPropagatedLocalPart A j)

/-- The signed remainder terms, starting with the trim of the
actual initial interaction. The contracted beta root remains untrimmed. -/
noncomputable def sourceRGSampledIrrelevantTree
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) :
    JetKernelTreePositiveIndex (sourceRGIntegration D g) Unit j → JetKernel D.shell.p :=
  letI : JetSamplingKernel := jetF54SamplingKernel D
  jetKernelTreeSampledPositiveFamily (sourceRGIntegration D g) D.shell A
    (fun _ : Unit => V.trim D.shell 0) j

/-- Theorem 5.17 [`thm:conditional-renormalized-trees`]. Normally summable signed tree representatives
give the trimmed remainder class. The summed beta rows are read at
the untrimmed output at the successor scale, in prescribed units. -/
noncomputable def ConditionalRenormalizedTreesSampledRepresentationStatement
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (κ ρ : ℝ) (j : ℕ) : Prop :=
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let s := infraredScale D.shell j
  let G := sourceRGIntegration D g
  let I := sourceRGSampledIrrelevantTree D g A V j
  let U := (coefficientRgSampledIntegratedKernel D g A V j).trim D.shell j
  let terms := jetKernelTreeContractedRootTerm G j
    (jetKernelTreeInputFamily s (A.localCoefficients j) I) (A.normalization j)
  let b := fun i => jetFlowLocalEncode ((terms i).localReadout (infraredScale D.shell (j + 1)))
  (∃ J : JetKernelTreePositiveIndex G Unit j → JetKernel D.shell.p,
    (∀ i, Quotient.mk (sourceRGActionSetoid D j) (J i) =
      Quotient.mk (sourceRGActionSetoid D j) (I i)) ∧
    (∑' i, (J i).normAt κ ρ s) < ⊤ ∧
    Quotient.mk (sourceRGActionSetoid D j) (JetKernel.tsum J) =
      Quotient.mk (sourceRGActionSetoid D j) U) ∧
    Summable (fun i => ‖b i‖) ∧
    (∑' i, b i) = jetFlowLocalEncode (sourceRGSampledGeneratedBeta D g A V j)

/-- The prescribed critical increment in outer-chart units. -/
noncomputable def sourceRGSampledCriticalBeta
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) : JetLocalCoefficients :=
  (coefficientRgSampledIntegratedAction D g H V (j + 1)).betaIncrement
    ⟨fun w => 2 * (H.localCoefficients j).nu w, (H.localCoefficients j).slope,
      (H.localCoefficients j).quartic⟩

/-- Quartic output before rescaling, with the incoming quartic subtracted. -/
noncomputable def sourceRGSampledUnrescaledQuarticContribution
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) : ℂ :=
  (sourceRGGaussianStep D g j (sourceRGSampledSourceFreeInput D g H V j)).symbol 3 id 0 -
    (H.localCoefficients j).quartic

/-- The same ratio acts on both field pairs of the unrescaled sampled jet. -/
theorem sourceRGSampledCriticalBeta_quartic_formula
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) :
    (sourceRGSampledCriticalBeta D g H V j).quartic =
      ((H.localCoefficients j).quartic +
        sourceRGSampledUnrescaledQuarticContribution D g H V j) /
          (H.normalization j) ^ 2 - (H.localCoefficients j).quartic := by
  unfold sourceRGSampledCriticalBeta SourceRGAction.betaIncrement
    coefficientRgSampledIntegratedAction sourceRGSampledUnrescaledQuarticContribution
    SourceRGAction.localPart
  simp only [Quotient.liftOn_mk, coefficientRgSampledIntegratedKernel_succ,
    JetKernel.localReadout, JetKernel.symbol_normalize]
  rw [show (3 + 1) / 2 = (2 : ℕ) by decide, inv_pow, div_eq_mul_inv]
  ring

end TiltedIsing.Impl.RG
