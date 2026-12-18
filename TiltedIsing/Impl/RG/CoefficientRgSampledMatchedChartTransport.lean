-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.DressedDispersionFamilyNodeExactZeros
import Mathlib.Tactic

/-! # Physical chart transport between witnesses of the sampled first step -/

public section

namespace TiltedIsing.Impl.RG

open Dimers

/-- The bare source data are determined by the chart. Their remaining
fields certify properties of that chart. -/
theorem dressedDispersionSourceData_eq_of_chart_eq
    {A B : DressedDispersionSourceData} (h : A.chart = B.chart) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- At a fixed parameter and outer scale, the physical setup uses the
canonical local inverse of the bare chart (§5.4.3 [`sec:physical-matching`]). The
admissibility witnesses only prove that the parameter is in its domain. -/
theorem sourceFastSetup_eq_of_chart_eq
    {A B : DressedDispersionSourceFastFamily}
    {y : DressedSourceParameter A.s₀.val A.bStar}
    {z : DressedSourceParameter B.s₀.val B.bStar}
    (hChart : A.source.chart = B.source.chart) (hs : A.s₀ = B.s₀)
    (hy : y.val = z.val) :
    sourceFastSetup A y = sourceFastSetup B z := by
  have hBare : A.source.toDressedDispersionSourceData = B.source.toDressedDispersionSourceData :=
    dressedDispersionSourceData_eq_of_chart_eq hChart
  have setup_congr (A₀ B₀ : DressedDispersionSourceData) (a b : {x : ℝ // 0 < x})
      (u v : PhysicalChartParameter)
      (hu : u ∈ physicalParameterChartDomain A₀.chart.D (A₀.chart.p 0)
        (A₀.chart.simpleZero 0) a)
      (hv : v ∈ physicalParameterChartDomain B₀.chart.D (B₀.chart.p 0)
        (B₀.chart.simpleZero 0) b)
      (hAB : A₀ = B₀) (hab : a = b) (huv : u = v) :
      dressedSourceSetupAt A₀ a u hu = dressedSourceSetupAt B₀ b v hv := by
    subst B₀ b v
    rfl
  change dressedSourceSetupAt A.source.toDressedDispersionSourceData A.s₀ y.val _ =
    dressedSourceSetupAt B.source.toDressedDispersionSourceData B.s₀ z.val _
  exact setup_congr _ _ _ _ _ _ _ _ hBare hs hy

/-- A sampled member's symbol and fast rows can be read on any exact-zero
family at its same weight, outer scale and parameter, throughout the
momentum plane. The signed first-step interaction also uses exterior
rows, which depend on the first-step support scale. -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.chartTransport_of_firstStepTie
    [LinearOrder FieldOccurrence] {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
    {s a c r : {u : ℝ // 0 < u}} {b : ℝ} {C : FirstStepFamilyConstants}
    {K : FirstStepFamilyData (DressedSourceParameter s.val b) C}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ)
    (hTie : O.TiedToMatchedMemberAt F β hβ ξ hξ w s b a c r C K)
    (E : DressedDispersionSourceExactZeroFamily)
    (hChart : E.source.chart = kasteleynFamilyChart w) (hs : E.s₀ = s) (hb : E.bStar = b) :
    ∃ z : DressedSourceParameter E.s₀.val E.bStar,
      (∀ k, D.shell.D k = physicalDressedDispersion (E.physicalSetup z) k) ∧
      ∀ y : DressedSourceParameter s.val b,
        ∀ y' : DressedSourceParameter E.s₀.val E.bStar, y.val = y'.val →
          ∀ x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement E.toFast y' x := by
  obtain ⟨hb₀, W, hsmall, hbsmall, _, _, y, _, _, _, _, hFast, _, _, _, hSymbol, _⟩ := hTie
  let A := kasteleynMovingFastFamilyOf w W s b hb₀ hsmall hbsmall
  have hAE : A.source.chart = E.toFast.source.chart := hChart.symm
  have hsAE : A.s₀ = E.toFast.s₀ := hs.symm
  let z : DressedSourceParameter E.s₀.val E.bStar :=
    ⟨y.val, by rw [hs, hb]; exact y.property⟩
  have hz := sourceFastSetup_eq_of_chart_eq
    (A := A) (B := E.toFast) (y := y) (z := z) hAE hsAE rfl
  refine ⟨z, fun k => ?_, fun u u' huu' x => ?_⟩
  · exact (hSymbol k).trans (congrArg (fun P => physicalDressedDispersion P k) hz)
  · have he := sourceFastSetup_eq_of_chart_eq
      (A := A) (B := E.toFast) (y := u) (z := u') hAE hsAE huu'
    rw [hFast u x]
    change dressedSourceFastSpatialMatrixElement A u x = _
    unfold dressedSourceFastSpatialMatrixElement dressedSourceFastCoefficientIntegrand
    rw [he]

/-- Admissibility at a common small scale and a common bare chart allows
different exterior support constants. Increasing the point bound leaves
the underlying physical setup unchanged. -/
theorem exists_distinct_movingSupportWitness
    (A : DressedSourceWitnessedData) :
    ∃ B : DressedSourceWitnessedData,
      B.toDressedDispersionSourceData = A.toDressedDispersionSourceData ∧
      firstStepFamilyMovingSupportConstant B = firstStepFamilyMovingSupportConstant A + 1 ∧
      ∃ u > 0, u ≤ dressedSourceFastScale A ∧ u ≤ dressedSourceFastScale B := by
  let P := A.witness.point
  let P' : DressedSourcePointEstimate A.toDressedDispersionSourceData :=
    { P with
      pointBound := P.pointBound + 1
      pointBound_pos := add_pos P.pointBound_pos one_pos
      point_spec := fun s hs hsmall b hb hbs y hy =>
        (P.point_spec s hs hsmall b hb hbs y hy).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.le)
            (Real.sqrt_nonneg _)) }
  let B : DressedSourceWitnessedData := { A with witness := { A.witness with point := P' } }
  refine ⟨B, rfl, ?_, min (dressedSourceFastScale A) (dressedSourceFastScale B),
    lt_min (dressedSourceFastScale_spec A).1 (dressedSourceFastScale_spec B).1,
    min_le_left _ _, min_le_right _ _⟩
  change A.witness.chart.matrixBound + (P.pointBound + 1) =
    A.witness.chart.matrixBound + P.pointBound + 1
  ring

end TiltedIsing.Impl.RG
