-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalChart
public import TiltedIsing.Impl.RG.CoefficientRgSampledScaledAnchor
import all TiltedIsing.Impl.Transfer.HmsosSampledSelectedBrouwerMember
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # The anchored rate on the selected tuning family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped ENNReal

/-- The outer-chart signed kernel of the tuning problem has a compact
anchored rate at the selected exterior and spatial weights. The
amplitude already includes the factor in the endpoint conversion.
Both rate constants precede temperature, density, and quadratic
parameter (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem hmsosI103SampledAnchoredRate_of_selectedRows
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}

    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) (a c : {x : ℝ // 0 < x})
    {pressure edge η : ℝ} (hPressure : 0 < pressure) (he : 0 < edge) (hη : 0 < η)
    (hFloor : ∀ w : W, pressure ≤ freeDimerPressure w.val.toLiquidHoneycombWeights)
    (hCost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * c.val) *
      Real.sqrt S.constants.scale ≤ pressure / 32)
    (hFast : edge ≤ S.constants.rowExponent) (hExt : edge ≤ S.constants.externalExponent)
    (haEdge : 2 * a.val ≤ edge) (haOne : 2 * a.val ≤ 1) (haPressure : 12 * a.val ≤ pressure / 4) :
    ∃ Cd cd : ℝ, 0 < Cd ∧ 0 < cd ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.slice β).betaRange)
        (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (split : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
        (w : W) (y : DressedSourceParameter S.s.val S.b.val),
        let K := S.familyAt w S.s S.b.val rfl rfl
        let signed := movingFirstStepSignedKernel split K L packing 1 S.sites y
        anchoredKernelNorm signed a c ≠ ⊤ ∧
          ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (S.s.val ^ 2)⁻¹) *
              anchoredKernelNorm signed a c ≤ ENNReal.ofReal (coefficientRgMovingScale Cd cd β) := by
  let K (w : W) := S.familyAt w S.s S.b.val rfl rfl
  have hWeight (w : W) : (K w).weights = w.val.toLiquidHoneycombWeights :=
    (selectedReindexedRows S w S.s S.b.val rfl rfl).1
  let E := firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * c.val)
  have hInputs : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W => S.constants)
      (fun w => freeDimerPressure (K w).weights) c.val pressure S.constants.scale
      S.constants.ordinaryMass E edge S.constants.externalMass S.constants.rowMass :=
    ⟨⟨by positivity [c.property], hPressure, S.constants.scale_pos, hCost,
      fun w => (hWeight w).symm ▸ hFloor w, fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩,
      c.property.le, he, fun _ => hFast, fun _ => hExt, fun _ => le_rfl, fun _ => le_rfl⟩
  obtain ⟨D, cd, hD, hcd, hAnchored⟩ :=
    coefficientRgMovingFirstStep_anchoredRate_uniform_at_exponent_of_spatialInputs
      hexistence hparity K F c.property hInputs a haEdge haOne haPressure
  let B := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (S.s.val ^ 2)⁻¹
  have hB : 0 < B := by dsimp [B]; positivity [S.s.property]
  refine ⟨B * D, cd, mul_pos hB hD, hcd, ?_⟩
  filter_upwards [hAnchored] with β hA
  intro hβ ξ hξ split L packing w y K' signed
  have h := hA hβ ξ hξ split w y L packing S.sites
  refine ⟨(h.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  change ENNReal.ofReal B * anchoredKernelNorm signed a c ≤ _
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hB.le, coefficientRgMovingScale]
  congr 1
  exact (mul_assoc B D _).symm

/-- The selected outer radius is below half the Fermi separation throughout
its chart. The same positive radius can be used in the member record and
the physical seed (§5.4.3 [`sec:physical-matching`]). -/
theorem HmsosI103SampledPhysicalChartAt.separated_at_outerScale
    {I : Type} {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledPhysicalChartAt I S) (v : I × DressedSourceParameter S.s.val S.b.val)
    (w w' : Fin 2) (hne : w ≠ w') :
    2 * S.s.val < momentumTorusDistance ((A.cutoff v).shell.p w) ((A.cutoff v).shell.p w') := by
  have hs : (A.cutoff v).shell.dStar = S.s := (A.physical_chart v).1.trans (S.s_eq (A.weight v))
  have hsep := (A.cutoff v).shell.zero_separation
  rw [hs] at hsep
  have hsmall : 2 * S.s.val < 8 * S.s.val := by linarith [S.s.property]
  fin_cases w <;> fin_cases w'
  · exact (hne rfl).elim
  · exact hsmall.trans hsep
  · exact hsmall.trans (by rwa [momentumTorusDistance_comm])
  · exact (hne rfl).elim

end TiltedIsing.Impl.Transfer
