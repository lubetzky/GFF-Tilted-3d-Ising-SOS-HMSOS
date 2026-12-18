-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteSourceCertificate

/-! # Shell budgets on the frame of any finite-source certificate -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG

/-- Read the physical shell budget and the outer-scale upper bound
at the same frame member that supplies the incoming polynomial.
These are the frame guards of
`LastModeSampledStoppedReadoutWithQuantitativeIncomingAt.positiveOrders_of_mixed_and_shellBudget`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem HmsosFiniteSourceCertificateData.shellBudget_and_scale
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (C : HmsosFiniteSourceCertificateData B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
    (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) :
    let M := (C.atFrame β hlarge hβ ξ hξ w hw).2.choose
    let D := M.chart
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D M.history.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    LastModeSampledF54ShellBudget D g ζ ((FH K hK).slice β).shapeConstant C.data.lo.val C.data.C ∧
      D.shell.dStar.val ≤ 1 := by
  intro M D R Dh g ζ
  obtain ⟨_, _, _, _, _, _, _, _, _, hBudget, _⟩ := C.point β hlarge hβ ξ hξ w hw
  have hRealized := (C.atFrame β hlarge hβ ξ hξ w hw).2.choose_spec.choose_spec.choose_spec.choose_spec.1
  exact ⟨hBudget, hRealized.1.le.trans C.frame.s_le_one⟩

end TiltedIsing.Impl.Transfer

end
