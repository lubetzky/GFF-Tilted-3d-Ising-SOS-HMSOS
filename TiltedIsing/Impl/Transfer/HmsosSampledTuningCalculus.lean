-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalChart
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.CoefficientRgSampledUniformSmallOuterShells
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import Mathlib.Tactic

/-! # A tuning calculus at the selected endpoint weight -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers RG Lozenge

/-- Any sufficiently small endpoint spatial weight can be the exact weight
of the tuning calculus. Its degree weight is available before the cutoff
and can be included in the common degree ceiling with the stopped frame
(Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosI103SampledTuningCalculus_of_supportBound
    (support : ℝ) (hSupport : 0 < support) :
    ∃ κCap sCap η : ℝ, 0 < κCap ∧ 0 < sCap ∧ 0 < η ∧
    ∀ (κ : {u : ℝ // 0 < u}), κ.val ≤ κCap →
    ∃ C : JetFlowConstants, C.κ = κ.val ∧ @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
    ∀ {I : Type} {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
      (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
      (A : HmsosI103SampledPhysicalChartAt I S),
    S.s.val ≤ sCap → S.constants.scale ≤ support * S.s.val →
    ∀ v (H : SourceCriticalHistory), let D := A.cutoff v
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      (∀ k, |R.z (k + 1)| ≤ η) →
      ∀ k, SourceRGShellBounds D k C.κ C.c₁ C.cΓ
        (criticalCausalShells (criticalHalfCutoff D)
          (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false k) := by
  obtain ⟨I, M, η, sCap, κPlanar, c₁, cΓ, _, _, hη, hsCap, hκPlanar, hc₁, hcΓ, shells⟩ :=
    coefficientRgSampledPhysicalShells_of_supportBound support hSupport
  letI : JetSamplingKernel := lastMode_commonF54SamplingKernel
  obtain ⟨bound, hbound, chooseCalc⟩ := jetFlow_choose_calculus_constants
  refine ⟨min bound κPlanar, sCap, η, lt_min hbound hκPlanar, hsCap, hη, ?_⟩
  intro κ hκ
  obtain ⟨C, hCκ, hC₁, hCΓ, hCalc⟩ := chooseCalc κ (hκ.trans (min_le_left _ _)) c₁ cΓ hc₁ hcΓ
  refine ⟨C, hCκ, hCalc, ?_⟩
  intro I W cap extExponent extBound S A hS hSupportS v H D R hz j
  let w := A.weight v
  let F := (S.exactZero w).toFast
  have hSupp : firstStepFamilyMovingSupportConstant F.source ≤ support := by
    apply le_of_mul_le_mul_right _ S.s.property
    have h := S.support_le w
    rw [S.s_eq w] at h
    exact h.trans hSupportS
  have hScale : F.s₀.val ≤ sCap := by
    change (S.exactZero w).s₀.val ≤ sCap
    rw [S.s_eq w]
    exact hS
  have hZ (k : ℕ) (_ : k ≤ j) : |R.z k| ≤ η := by
    cases k with
    | zero => rw [R.z_zero, abs_zero]; exact hη.le
    | succ k => exact hz k
  rw [hCκ, hC₁, hCΓ]
  exact lastMode_sourceShellBounds_weakenWeight κ.property.le (hκ.trans (min_le_right _ _))
    ((shells w.val.toLiquidHoneycombWeights F (S.chart_eq w) hSupp hScale (A.parameter v) D
      (A.physical_chart v)).2.2 R.z R.Z R.z_zero R.Z_zero (fun k => (R.step k).2) j hZ)

end TiltedIsing.Impl.Transfer
