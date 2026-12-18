-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledSelectedTwoHistory
public import TiltedIsing.Impl.RG.CoefficientRgSampledCompactTwoHistory
import Mathlib.Tactic

/-! # Compact-uniform sampled forcing on the fixed-zero chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ENNReal

/-- The compact two-history estimate on the fixed-zero chart furnished by
the framed selection. The analogue of the fixed-source cutoff ceiling
now precedes the entire selected family. The endpoint and chart parameter
are exactly those used in the compensated interaction. -/
theorem i103SelectedTuningTwoHistory_of_S2
    (hS2 : S2) (support : ℝ) (hSupport : 0 < support) (κmax : {u : ℝ // 0 < u}) :
    ∃ (K : JetFlowConstants) (εdeg : ConditionalRGDegreeParameter) (capScale C : ℝ),
      0 < capScale ∧ 0 < C ∧ K.κ ≤ κmax.val ∧ K.ρ ≤ εdeg.val⁻¹ ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler K ∧
      ∀ {I : Type} {W : Set NormalizedLiquidWeight}
        {cap extExponent extBound : ℝ}
        (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
        (A : HmsosI103SampledPhysicalChartAt I S) (i₀ : I),
        S.s.val ≤ capScale → S.constants.scale ≤ support * S.s.val →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ HmsosI103SampledPhysicalTwoHistoryAt A K εdeg ε₀ C := by
  obtain ⟨K, εdeg, capScale, C, hCap, hC, hκ, hρ, hK, hTwo⟩ :=
    i103SampledCompactTwoHistory_of_S2 hS2 support hSupport κmax
  refine ⟨K, εdeg, capScale, C, hCap, hC, hκ, hρ, hK, ?_⟩
  intro I W cap extExponent extBound S A i₀ hs hSupportS
  let X := I × DressedSourceParameter S.s.val S.b.val
  have hZero : physicalChartParameterNorm 0 ≤ S.b.val * S.s.val := by
    simpa [physicalChartParameterNorm] using (mul_nonneg S.b.property.le S.s.property.le)
  let v₀ : X := (i₀, ⟨0, hZero⟩)
  let F (v : X) := (S.exactZero (A.weight v)).toFast
  have hSupport' (v : X) : firstStepFamilyMovingSupportConstant (F v).source ≤ support := by
    have h := S.support_le (A.weight v)
    rw [S.s_eq (A.weight v)] at h
    exact le_of_mul_le_mul_right (h.trans hSupportS) S.s.property
  have hS (v : X) : (F v).s₀ = S.s := S.s_eq (A.weight v)
  have hScale (v : X) : (A.cutoff v).shell.dStar = S.s := (A.physical_chart v).1.trans (hS v)
  obtain ⟨ε₀, he, h⟩ := hTwo v₀
    (fun v => (A.weight v).val.toLiquidHoneycombWeights) F A.parameter A.cutoff
    (fun v => S.chart_eq (A.weight v)) hSupport'
    (fun v => by rw [hS v]; exact hs) A.physical_chart
    (fun v => (hScale v).trans (hScale v₀).symm)
  refine ⟨ε₀, he, fun v E hp δ hδ hδK hEnd => ?_⟩
  simpa only [hS v, A.parameter_eq v] using h v E hp δ hδ hδK (by rwa [hS v])


end TiltedIsing.Impl.Transfer
