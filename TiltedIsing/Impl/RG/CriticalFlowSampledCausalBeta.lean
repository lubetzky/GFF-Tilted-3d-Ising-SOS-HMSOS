-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledRecursion
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization

/-! # Critical forcing for the outer-chart recursion -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- §5.4.2 [`sec:critical-flow`]. Integrate on the outer chart with the sampled
normalization and read the untrimmed output in half-chart units before
subtracting engineering transport and the reference kinetic absorption. -/
noncomputable def sourceSampledCausalCriticalBeta
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) (j : ℕ) : JetLocalCoefficients :=
  let Dh := criticalHalfCutoff D
  let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let ζ := fun k => 1 + (R.z (k + 1) : ℂ)
  let A := sourceCriticalPrescribedHistory H ζ
  let g := criticalCausalShells Dh full R.z R.Z false
  let U := coefficientRgSampledIntegratedKernel D g (criticalOuterHistory A) V (j + 1)
  let B := U.localReadout (infraredScale Dh.shell (j + 1))
  let a := A.localCoefficients j
  ⟨fun w => B.nu w - 2 * a.nu w,
    fun w i => B.slope w i - a.slope w i -
      (R.z (j + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) / ζ j,
    B.quartic - a.quartic⟩

/-- The two bounds of §5.4.2 [`sec:critical-flow`] evaluated on the sampled causal
prescribed-history beta, with the same initial endpoint for both histories. -/
@[expose] noncomputable def SourceCausalCriticalTwoHistory
    (D : AdaptedInfraredCutoffData)
    (V₀ : JetKernel D.shell.p) (ε ρ δ C : ℝ) : Prop :=
  let F := fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V₀ H j)
  (∀ H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε ρ →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j‖)) ≤
      ENNReal.ofReal (C * (δ + ε * (ρ + infraredScale (criticalHalfCutoff D).shell 0) + ε ^ 2))) ∧
  ∀ H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
    SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
    H.lambda 0 = H'.lambda 0 →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j - F H' j‖)) ≤
      ENNReal.ofReal (C * (ε + infraredScale (criticalHalfCutoff D).shell 0 + δ / ε)) *
        sourceCriticalHistoryDistance H H'

/-- Size and two-history difference inequalities on the sampled
betas of a common initial endpoint, at the supplied normalization rule
and shells. A uniformity theorem must choose C before the small s₀. -/
@[expose] noncomputable def SourceCriticalTwoHistoryAtPrescribedNormalization
    (D : AdaptedInfraredCutoffData) (V₀ : JetKernel D.shell.p)
    (ζ : CriticalQuarticHistory → ℕ → ℂ)
    (shells : CriticalQuarticHistory → SourceRGNormalizedShells)
    (ε ρ δ C : ℝ) : Prop :=
  let Dh := criticalHalfCutoff D
  let F := fun (H : SourceCriticalHistory) j =>
    let P := sourceCriticalPrescribedHistory H (ζ H.lambda)
    let A := criticalOuterHistory P
    let B := (coefficientRgSampledIntegratedKernel D (shells H.lambda) A V₀ (j + 1)).localReadout
      (infraredScale Dh.shell (j + 1))
    let a := P.localCoefficients j
    jetFlowLocalEncode ⟨fun w => B.nu w - 2 * a.nu w, fun w i => B.slope w i - a.slope w i,
      B.quartic - a.quartic⟩
  (∀ H, SourceCriticalHistorySmall H ε ρ →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j‖)) ≤
      ENNReal.ofReal (C * (δ + ε * (ρ + infraredScale Dh.shell 0) + ε ^ 2))) ∧
  ∀ H H', SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
    H.lambda 0 = H'.lambda 0 →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j - F H' j‖)) ≤
      ENNReal.ofReal (C * (ε + infraredScale Dh.shell 0 + δ / ε)) *
        sourceCriticalHistoryDistance H H'

/-- Sampled diagnostic for the pure constant quartic history
(eq. (5.17) [`eq:reference-constant-history`]). The shells and normalization ratios are prescribed
for the same constant history. The bound reads the quartic symbol of
the untrimmed sampled successor and subtracts the incoming quartic. -/
noncomputable def SourceReferenceConstantHistorySampledAtPrescribedNormalization
    (D : AdaptedInfraredCutoffData)
    (ζ : ℝ → ℕ → ℂ) (shells : ℝ → SourceRGNormalizedShells) : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ ε₀ → ∀ j : ℕ,
    let H : JetKernelPrescribedHistory := ⟨fun _ => ⟨0, 0, t⟩, ζ t⟩
    ‖(coefficientRgSampledIntegratedKernel D (shells t) (criticalOuterHistory H)
      (JetKernel.zero D.shell.p) (j + 1)).symbol 3 id 0 - t‖ ≤
      C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)

end TiltedIsing.Impl.RG
