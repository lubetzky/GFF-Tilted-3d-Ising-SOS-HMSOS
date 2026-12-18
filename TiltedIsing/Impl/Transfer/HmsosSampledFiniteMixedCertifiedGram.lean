-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCertifiedPositive
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinear

/-! # The Gram and field budgets on the actual matched Wick data -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The stopped pairing and the raw planar sourced contraction use
the same causal multipliers and field ratios. This transfers the
quotient Gram normalization and both field reserves to the exact Wick
data on the certificate's normalization member (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.matchedShellBudgetAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
    (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) :
    let C := h.data
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    let M := (C.atFrame β hlarge hβ ξ hξ w hw).2.choose
    LastModeSampledF54ShellBudget M.chart Q.matched.normalizedShells
      Q.matched.prescribedHistory.normalization ((FH K hK).slice β).shapeConstant C.data.lo.val C.data.C := by
  intro C Q M
  let D := M.chart
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D M.history.lambda)
  let Dh := criticalHalfCutoff D
  let g := criticalCausalShells Dh
    (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
  let ζ (j : ℕ) := 1 + (R.z (j + 1) : ℂ)
  have hMember := (C.atFrame β hlarge hβ ξ hξ w hw).2.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨_, hChart, hHistory, _, _⟩ := hMember
  obtain ⟨_, _, _, _, _, _, _, _, _, hCausal, _⟩ := Q.member
  have hField : Q.matched.prescribedHistory.normalization = ζ := by
    funext j
    rw [Q.matched.prescribedNormalization_eq_of_flowIsCausal hCausal j]
    dsimp only [ζ, R, D]
    rw [hChart, hHistory]
  have hShell : Q.matched.normalizedShells = g := by
    obtain ⟨_, _, -, -, -, hH, -, -, hShell, -, -⟩ := hCausal
    dsimp only [g, Dh, R, D]
    rw [hChart, hHistory, hH, hShell]
  rw [hField, hShell]
  exact (C.shellBudget_and_scale β hlarge hβ ξ hξ w hw).1

end TiltedIsing.Impl.Transfer

end
