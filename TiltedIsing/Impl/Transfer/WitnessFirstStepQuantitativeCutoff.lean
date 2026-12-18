-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepPressureCutoffEligibility
public import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformPlanarExterior

/-! # The quantitative cutoff for compact-weight witness bounds -/

public section
namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG Filter
open scoped ENNReal

/-- A single cutoff family for the chart bounds and the marked first
integration. Only the weight affects the selected member once the degree
weight and analytic cap are fixed (§5.5.2 [`sec:finite-volume-sources`]; Proposition 5.46 [`prop:witness-first-integration`]). -/
@[expose] noncomputable def witnessFirstStepQuantitativeCutoffFamily
    {Ξ : Type} (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) : RgCutoffFamily Ξ :=
  let exterior := witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey
    firstParametersProfile.support
  fun _ _ _ w _ => witnessFirstStepPressureCutoff c dcap exterior.choose hc hdcap
    exterior.choose_spec.choose_spec.1 w

/-- The geometry of the quantitative cutoff agrees with the first-step
carrier used in the exact marked insertion identity. -/
theorem witnessFirstStepQuantitativeCutoffFamily_spec
    {Ξ : Type} (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    let cut := witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap β ξ T w y
    cut.cutoff.weights = w ∧ cut.profile = firstParametersProfile ∧ cut.cutoff.d.1 ≤ dcap ∧
      6 * cut.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ := by
  let exterior := witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey
    firstParametersProfile.support
  exact witnessFirstStepPressureCutoff_spec c dcap exterior.choose hc hdcap
    exterior.choose_spec.choose_spec.1 w

/-- The quantitative family satisfies the full first-step chart contract
at every liquid weight, including the source-polydisc rooted budgets. -/
theorem witnessFirstStepQuantitativeCutoffFamily_budgets
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    WitnessFirstStepChartEligibility family w c dcap
      (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap β ξ T w y) := by
  let exterior := witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey
    firstParametersProfile.support
  obtain ⟨hM, hb, hplanar⟩ := exterior.choose_spec.choose_spec
  let v : NormalizedLiquidWeight := ⟨(w.a, w.b, w.c), w.a_pos, w.b_pos, w.c_pos,
    w.a_lt, w.b_lt, w.c_lt, w.max_eq_one⟩
  exact witnessFirstStepPressureCutoff_eligibility_of_externalEstimates family hparity hexistence
    v c dcap exterior.choose exterior.choose_spec.choose hc hdcap hM hb (hplanar w)

/-- The radius floor, fast row interval, ordinary and marked chart budgets,
and canonical insertion estimate all hold at the same quantitative cutoff.
The constants are common over the compact set and the unit twists
(§5.5.2 [`sec:finite-volume-sources`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessFirstStepQuantitativeCutoffFamily_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) :
    let cutOf : RgCutoffFamily Ξ := witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap
    (∃ d₀ > 0, ∀ (β : ℝ) (ξ : Ξ) (T : RGTorusShape) w, w ∈ K → ∀ y,
      d₀ ≤ (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff.d.1) ∧
    (∃ r G L K₀ b₀ : ℝ, 0 < r ∧ 0 < G ∧ 1 ≤ L ∧ 0 < K₀ ∧ 0 < b₀ ∧
      (∀ (β : ℝ) (ξ : Ξ) (T : RGTorusShape) w, w ∈ K → ∀ (y : Fin 3 → ℂ),
        IsUnitTwist y → ∀ s : ℝ, 0 ≤ s → s ≤ r →
        ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
          (∑' z, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2*s)
            (torusFirstStepActualFastPhysicalValue (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y)
            x z) ≤ ENNReal.ofReal G) ∧
      WitnessUniformTorusChartBudgets D marked K cutOf c r L K₀ b₀) ∧
    WitnessFirstIntegrationCanonicalWithUnit D marked K cutOf c := by
  let exterior := witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey
    firstParametersProfile.support
  obtain ⟨hM, hb, hplanar⟩ := exterior.choose_spec.choose_spec
  let mass := exterior.choose
  let rate := exterior.choose_spec.choose
  obtain ⟨p, hp, hpK⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  obtain ⟨d₀, hd₀, hfloor, _⟩ :=
    witnessFirstStepPressureCutoff_radiusBounds K hK c p dcap mass hc hp hdcap hM hpK
  obtain ⟨r, G, L, K₀, b₀, hr, hG, hL, hK₀, hb₀, hrow, hcharts⟩ :=
    witnessFirstStep_chartBudgets_of_uniformExternal D marked K hK hparity hexistence
      c p dcap mass rate hc hp hdcap hM hb hpK (fun w _ => hplanar w.toLiquidHoneycombWeights)
  exact ⟨⟨d₀, hd₀, fun _ _ _ w hw _ => hfloor w hw⟩,
    ⟨r, G, L, K₀, b₀, hr, hG, hL, hK₀, hb₀, hrow, hcharts⟩,
    witnessFirstIntegrationCanonicalWithUnit_of_commonCutoffBudgets D marked K _ c hc
      p r G L K₀ b₀ hp hr hG hL hK₀ hb₀ hpK hrow hcharts⟩

/-- Statement for `eq:witness-insertion-smallness` (Proposition 5.46 [`prop:witness-first-integration`]).
The input is the marked coefficient family, the two free-liquid inputs and
a compact liquid weight set. The cutoff is fixed by the common exterior
mass before the temperature, torus, twist and witness are chosen.
`WitnessFirstIntegrationCanonicalStatement` quantifies the norm parameters
and positive decay constants, then large β and N. It bounds the actual
quotient kernel for every unit twist, mark and size, including scalar terms
and noncontractible witnesses. -/
theorem witnessFirstIntegrationCanonical_quantitativeCutoff
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) :
    WitnessFirstIntegrationCanonicalStatement D marked K
      (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) :=
  (witnessFirstStepQuantitativeCutoffFamily_uniform D marked K hK hparity hexistence
    c dcap hc hdcap).2.2.canonical hc

/-- The compact-weight bound applies to the exact balanced quotient of the
marked insertion by the zero-source first-step partition unit. This is
the input for the infrared one-insertion estimate on the same cutoff
(Proposition 5.46 [`prop:witness-first-integration`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessFirstIntegrationBalanced_quantitativeCutoff
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) :
    ∃ a > 0, WitnessFirstIntegrationBalancedBound D marked K
      (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) a c := by
  let cutOf : RgCutoffFamily Ξ := witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap
  obtain ⟨a, C, c₁, ha, hC, hc₁, h⟩ :=
    (witnessFirstStepQuantitativeCutoffFamily_uniform D marked K hK hparity hexistence
      c dcap hc hdcap).2.2
  refine ⟨a, ha, C, c₁, hC, hc₁, ?_⟩
  filter_upwards [h] with β hβ hβmem
  obtain ⟨N, hN⟩ := hβ hβmem
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hscale w hw y hy x size hsize
  obtain ⟨d, ⟨out⟩⟩ := exists_quotientHexVertex_equiv T
  obtain ⟨hunit, hnorm⟩ := hN ξ hξ T hT hscale w hw y hy d out
  let cut := cutOf β ξ T w.toLiquidHoneycombWeights y
  obtain ⟨hwcut, _, _, hsep⟩ :=
    witnessFirstStepQuantitativeCutoffFamily_spec c dcap hc hdcap β ξ T w.toLiquidHoneycombWeights y
  have hsep' : 6 * cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖ := by
    change cut.cutoff.weights = w.toLiquidHoneycombWeights at hwcut
    simpa only [hwcut] using hsep
  refine ⟨d, out, witnessUnitSpatialKernel D marked β hβmem ξ hξ T hT x size hsize cut y c out,
    ?_, ?_, hnorm x size hsize⟩
  · exact (witnessFirstIntegrationQ_eq_unitSpatialOutput D marked β hβmem ξ hξ T hT x size hsize
      cut y c hc.ne' out hsep' hunit).symm
  · exact witnessUnitSpatialKernel_colourBalanced D marked β hβmem ξ hξ T hT x size hsize cut y c out

end TiltedIsing.Impl.Transfer
