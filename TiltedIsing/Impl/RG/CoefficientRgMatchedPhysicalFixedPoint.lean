-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensationReality
import Mathlib.Tactic

/-! # Matching with the actual first-step and tuned jets -/

public section

namespace TiltedIsing.Impl.RG

/-- The source matching map can be formed from jets defined only on the
closed physical chart. A fixed point gives agreement of the outer plus
jets, which can then certify the full initial readout (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgMatchedOuterJet_of_chartBounds
    (hB : BrouwerFixedPointInput) {s b d M C : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (hM : 3 * (C + 1) < M) (hMpos : 0 ≤ M)
    (hmargin : M * d < b * s)
    (q : DressedSourceParameter s b → PhysicalChartParameter)
    (σ : DressedSourceParameter s b → ℂ)
    (g : DressedSourceParameter s b → ℂ × ℂ)
    (hq : Continuous q) (hσ : Continuous σ) (hg : Continuous g)
    (hqbound : ∀ y, ‖q y‖ ≤ C * d)
    (hsmall : ∀ y, s⁻¹ * ‖σ y‖ + ‖g y‖ ≤ d) :
    ∃ y : DressedSourceParameter s b, physicalChartParameterNorm y.val ≤ M * d ∧
      q y = y.val + matchedBulkFlowCorrection s (σ y) (g y) := by
  classical
  let q' (y : PhysicalChartParameter) :=
    if h : physicalChartParameterNorm y ≤ b * s then q ⟨y, h⟩ else 0
  let σ' (y : PhysicalChartParameter) :=
    if h : physicalChartParameterNorm y ≤ b * s then σ ⟨y, h⟩ else 0
  let g' (y : PhysicalChartParameter) :=
    if h : physicalChartParameterNorm y ≤ b * s then g ⟨y, h⟩ else 0
  have eq_q (y : DressedSourceParameter s b) : q' y.val = q y := dite_eq_left y.property
  have eq_σ (y : DressedSourceParameter s b) : σ' y.val = σ y := dite_eq_left y.property
  have eq_g (y : DressedSourceParameter s b) : g' y.val = g y := dite_eq_left y.property
  have hq' : ContinuousOn q' {y | physicalChartParameterNorm y ≤ b * s} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hq.congr (fun y => (eq_q y).symm)
  have hσ' : ContinuousOn σ' {y | physicalChartParameterNorm y ≤ b * s} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hσ.congr (fun y => (eq_σ y).symm)
  have hg' : ContinuousOn g' {y | physicalChartParameterNorm y ≤ b * s} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hg.congr (fun y => (eq_g y).symm)
  obtain ⟨hcont, hbound⟩ := matchedBulkFlow_matchingMap_of_continuousJets s b C d
    q' σ' g' hs hq' hσ' hg'
    (fun y hy => by rw [eq_q ⟨y, hy⟩]; exact hqbound ⟨y, hy⟩)
    (fun y hy => by rw [eq_σ ⟨y, hy⟩, eq_g ⟨y, hy⟩]; exact hsmall ⟨y, hy⟩)
  obtain ⟨y, hy, he⟩ := matchedBulkFlow_fixedPoint_of_brouwer hB
    (fun y => q' y - matchedBulkFlowCorrection s (σ' y) (g' y)) s b (3 * (C + 1)) d M
    hd hM (mul_nonneg hMpos hd) hmargin hcont hbound
  let z : DressedSourceParameter s b := ⟨y, hy.trans hmargin.le⟩
  refine ⟨z, hy, ?_⟩
  change q' y - matchedBulkFlowCorrection s (σ' y) (g' y) = y at he
  rw [eq_q z, eq_σ z, eq_g z] at he
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp he)

end TiltedIsing.Impl.RG
