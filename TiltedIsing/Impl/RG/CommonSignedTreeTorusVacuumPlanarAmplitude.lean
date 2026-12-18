-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumEndpointIncidence
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterLiftedAmplitude
import Mathlib.Tactic

/-! # The signed vacuum amplitude on a regular allocated planar endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- The coefficient of the prescribed ordered source word at a single
planar endpoint, in physical pair order. The normalized allocated
coefficient is one at each incident edge, including a repeated edge.
An unmarked free input has zero amplitude. -/
@[expose] noncomputable def vacuumPlanarAllocatedAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (P : TorusFirstTreesPlanarInput)
    (es : List CoefficientRgEdge) : ℂ :=
  if P.isRight ∧ es = [] then 0 else
    (-1 : ℂ)^P.edges.card *
      (P.bareCoefficient D β ξ *
        ∏ e ∈ P.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) e) *
      (es.map (fun e => if torusFirstStepSourceEdge e ∈ P.edges then (1 : ℂ) else 0)).prod

private theorem vacuumBareAmplitude_mul_siteGauges_of_regular
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {J : Finset (RGTorusEdgeOrbit T)} (q : TorusFirstTreesInput T J) (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hchart : ∀ p, P = .inl p → Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset p) : Set HexCoord))
    (hq : q.map id Subtype.val = P.project T hi)
    (hsmall : P.isLeft → (rgTorusPatternSize (torusFirstTreesInputPattern q) : ℝ) <
      D.cstar * (T.scale : ℝ)) :
    (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern q) *
      torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y q) *
      (∏ e ∈ P.edges, torusFirstTreesBlackSiteGauge y e.1.1 *
        torusFirstTreesWhiteSiteGauge y e.2.1) =
    (-1 : ℂ)^P.edges.card * (P.bareCoefficient D β ξ *
      ∏ e ∈ P.edges, rgPlanarBerezinEdgeCoefficient cut.cutoff.weights (fun _ => 1) e) := by
  cases P with
  | inl p =>
    cases q with
    | inr e => cases hq
    | inl q =>
      have h := physicalTorusOuterAmplitude_mul_liftedGauges D β hβ ξ hξ hT cut y hy₀ hy₁ hy₂
        (fun _ => 0) (.inl p) hi hchart (.inl q) hq hsmall
      simpa [physicalTorusOuterAmplitude, torusFirstTreesInputSourceFactor,
        physicalTorusOuterLiftedSourceFactor, rgPlanarPatternSourceMultiplier, rgTorusPatternSourceMultiplier]
        using h
  | inr p =>
    cases q with
    | inl q => cases hq
    | inr q =>
      have he : Complex.exp 1 - 1 ≠ 0 := by
        intro h
        have h' : Complex.exp 1 = 1 := sub_eq_zero.mp h
        have hreal := congrArg Complex.re h'
        rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_exp, Complex.ofReal_re,
          Complex.ofReal_re] at hreal
        linarith [Real.one_lt_exp_iff.mpr (zero_lt_one : (0 : ℝ) < 1)]
      have h := physicalTorusOuterAmplitude_mul_liftedGauges D β hβ ξ hξ hT cut y hy₀ hy₁ hy₂
        (fun _ => 1) (.inr p) hi hchart (.inr q) hq hsmall
      apply mul_right_cancel₀ he
      simp only [physicalTorusOuterAmplitude, torusFirstTreesInputSourceFactor,
        physicalTorusOuterLiftedSourceFactor] at h
      exact (by
        convert h using 1 <;> ring)

/-- The extracted physical derivative multiplied by the complete paired
site gauges equals the signed amplitude of the allocated planar
endpoint. The incidence condition is checked on each ordered label,
so no multiplicity is divided out when two labels coincide. -/
theorem physicalTorusOuterAmplitude_directional_mul_siteGauges_of_incidence
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {J : Finset (RGTorusEdgeOrbit T)} (q : TorusFirstTreesInput T J) (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hchart : ∀ p, P = .inl p → Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset p) : Set HexCoord))
    (hq : q.map id Subtype.val = P.project T hi)
    (hsmall : P.isLeft → (rgTorusPatternSize (torusFirstTreesInputPattern q) : ℝ) <
      D.cstar * (T.scale : ℝ))
    {E : Finset CoefficientRgEdge} (vs : List (E × CoefficientRgEdge))
    (hf : ∀ e ∈ vs, rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.1.val) ∈ torusFirstTreesInputSourceEdges q ↔
      torusFirstStepSourceEdge e.2 ∈ P.edges) :
    sourceDirectionalDerivative (vs.map (fun e => Pi.single e.1 1))
        (fun X : CoefficientRgFiniteSource E => physicalTorusOuterAmplitude D β ξ hT cut y
          (torusFirstStepProjectSources T E X) q) 0 *
      (∏ e ∈ P.edges, torusFirstTreesBlackSiteGauge y e.1.1 *
        torusFirstTreesWhiteSiteGauge y e.2.1) =
      vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights P (vs.map Prod.snd) := by
  have htag : torusFirstTreesPureSource q = P.isRight := by
    cases P <;> cases q <;> first | rfl | cases hq
  have he : ((vs.map Prod.fst).map (fun e => if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge
      (Subtype.val e)) ∈ torusFirstTreesInputSourceEdges q then (1 : ℂ) else 0)) =
      (vs.map Prod.snd).map (fun e => if torusFirstStepSourceEdge e ∈ P.edges then (1 : ℂ) else 0) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_def, hf e he]
  have hbase := vacuumBareAmplitude_mul_siteGauges_of_regular D β hβ ξ hξ hT cut y hy₀ hy₁ hy₂ q P
    hi hchart hq hsmall
  let d (e : E) : CoefficientRgFiniteSource E := Pi.single e 1
  have hd : vs.map (d ∘ Prod.fst) = (vs.map Prod.fst).map d := by rw [List.map_map]
  change sourceDirectionalDerivative (vs.map (d ∘ Prod.fst)) _ 0 * _ = _
  rw [hd, physicalTorusOuterAmplitude_directional_eq_incidence D β ξ hT cut y q (vs.map Prod.fst)]
  rw [htag, he]
  unfold vacuumPlanarAllocatedAmplitude
  by_cases hp : P.isRight = true ∧ vs = []
  · have hfst : P.isRight = true ∧ vs.map Prod.fst = [] := ⟨hp.1,List.map_eq_nil_iff.mpr hp.2⟩
    have hsnd : P.isRight = true ∧ vs.map Prod.snd = [] := ⟨hp.1,List.map_eq_nil_iff.mpr hp.2⟩
    rw [ite_eq_left hfst, ite_eq_left hsnd, zero_mul]
  · have hfst : ¬ (P.isRight = true ∧ vs.map Prod.fst = []) :=
      fun h => hp ⟨h.1,List.map_eq_nil_iff.mp h.2⟩
    have hsnd : ¬ (P.isRight = true ∧ vs.map Prod.snd = []) :=
      fun h => hp ⟨h.1,List.map_eq_nil_iff.mp h.2⟩
    rw [ite_eq_right hfst, ite_eq_right hsnd, mul_right_comm, hbase]

end TiltedIsing.Impl.RG.Packet3

