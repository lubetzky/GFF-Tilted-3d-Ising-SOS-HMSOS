-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalChart
public import TiltedIsing.Impl.Transfer.HmsosSampledTuningSeed
import all TiltedIsing.Impl.Transfer.HmsosSampledSelectedBrouwerMember
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledSignedSeedContinuity
import all TiltedIsing.Impl.RG.DressedDispersionFamilyFastRegularity
import TiltedIsing.Impl.RG.MovingFirstIntegrationFermiPoints
import Mathlib.Tactic

/-! # The signed seed on each ordinary matching fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter
open scoped ENNReal

/-- The signed first step is coefficientwise continuous on each fixed-weight
fibre. The domination threshold precedes the slice and the weight
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem hmsosI103SampledSignedContinuous_fixedWeights
    [LinearOrder FieldOccurrence]
    (F : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    {c pressure : ℝ} (hc : 1 ≤ c) (hPressure : 0 < pressure)
    (hFloor : ∀ w : W, pressure ≤ freeDimerPressure w.val.toLiquidHoneycombWeights)
    (hCost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * c) *
      Real.sqrt S.constants.scale ≤ pressure / 32) :
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.slice β).betaRange) ξ
      (hξ : ξ ∈ (F.slice β).parameterRange)
      (split : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
      (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (w : W) support,
      Continuous fun y =>
        movingFirstStepSignedKernel split (S.familyAt w S.s S.b.val rfl rfl) L packing 1 S.sites y support := by
  let K (w : W) := S.familyAt w S.s S.b.val rfl rfl
  let edge := min S.constants.rowExponent S.constants.externalExponent
  let E := firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * c)
  have hInputs : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W => S.constants)
      (fun w => freeDimerPressure (K w).weights) c pressure S.constants.scale
      S.constants.ordinaryMass E edge S.constants.externalMass S.constants.rowMass :=
    ⟨⟨by positivity [zero_le_one.trans hc], hPressure, S.constants.scale_pos, hCost,
      fun w => (selectedReindexedRows S w S.s S.b.val rfl rfl).1.symm ▸ hFloor w,
      fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩,
      zero_le_one.trans hc, lt_min S.constants.rowExponent_pos S.constants.externalExponent_pos,
      fun _ => min_le_left _ _, fun _ => min_le_right _ _, fun _ => le_rfl, fun _ => le_rfl⟩
  let y₀ : DressedSourceParameter S.s.val S.b.val :=
    ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg S.b.property.le S.s.property.le⟩
  have hFast (w : W) (x : HexCoord) : Continuous fun y => (K w).covariance.kernel y x := by
    let z (y : DressedSourceParameter S.s.val S.b.val) :
        DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar :=
      ⟨y.val, by simpa only [S.s_eq w, S.b_eq w] using y.property⟩
    have hz : Continuous z := continuous_subtype_val.subtype_mk _
    have hRows := (selectedReindexedRows S w S.s S.b.val rfl rfl).2.2
    exact (((S.exactZero w).toFast.fastFixedSpatialContinuity x).comp hz).congr
      fun y => (hRows y (z y) rfl x).symm
  have hExt (w : W) (y : DressedSourceParameter S.s.val S.b.val) :
      (K w).externalMultiplier y = (K w).externalMultiplier y₀ := by
    have h := (selectedReindexedRows S w S.s S.b.val rfl rfl).2.1
    exact (funext (h y)).trans (funext (h y₀)).symm
  have h := coefficientRgMovingFirstStep_continuous_uniform_of_spatialInputs
    hexistence hparity K F hc hInputs (fun _ => y₀) hFast hExt
  filter_upwards [h] with β h
  exact fun hβ ξ hξ split L packing w support => h hβ ξ hξ split w L packing S.sites support

/-- Continuity of the physical points of a fixed-weight fibre, with the
same moving inverse branch as the first integration. -/
theorem hmsosI103SampledPoints_continuous_fixedWeight
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
      AdaptedInfraredCutoffData)
    (hD : ∀ w y, S2PhysicalChart (S.exactZero w).toFast y (D w y))
    (w : W) (ω : Fin 2) :
    Continuous fun y => ((HmsosI103SampledPhysicalChartAt.ofFixedWeights S D hD).cutoff (w, y)).shell.p ω := by
  let A := HmsosI103SampledPhysicalChartAt.ofFixedWeights S D hD
  let z (y : DressedSourceParameter S.s.val S.b.val) :
      DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar :=
    ⟨y.val, by simpa only [S.s_eq w, S.b_eq w] using y.property⟩
  have hz : Continuous z := continuous_subtype_val.subtype_mk _
  exact ((movingFirstStepFermiPoints_continuous (S.exactZero w).toFast ω).comp hz).congr
    fun y => (congrFun (A.physical_chart (w, y)).2.1 ω).symm

end TiltedIsing.Impl.Transfer
