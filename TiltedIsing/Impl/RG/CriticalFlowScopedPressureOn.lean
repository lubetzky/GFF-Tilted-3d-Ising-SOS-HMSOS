-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPressureChart
public import TiltedIsing.Impl.RG.CoefficientRgCanonicalLawAtRateScopedOn
public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorSourceComparison
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorComparison
import TiltedIsing.Impl.RG.HmsosLeafCompactWeights
import TiltedIsing.Impl.RG.CriticalFlowCofinalTori
import TiltedIsing.Impl.RG.CoefficientRgSectorScopedCylinderOn
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The pressure chart from canonical source and normalization estimates -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Set Topology Transfer

/-- The scoped local limit and two-sided native normalization give the
pressure chart on any compact convex neighborhood within the liquid chart.
The common cofinal sequence provides uniform convergence of both gradient
coordinates. All tori above the normalization cutoff satisfy the same
additive pressure bound (Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalPressureChart_of_scopedLawOn_and_normalization
    {F : TemperatureIndexedFamily (ℝ × ℝ)} (W : CoefficientRgCompactLiquidWeightSet)
    {K : Set (ℝ × ℝ)} {hK : K ⊆ F.parameterRange}
    (hlocal : CoefficientRgCanonicalLawAtRateScopedOn F K hK (1 / 2)) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (hb : β ∈ (F.slice β).betaRange),
      (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.slice β).tori) ∧
        Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
      ∀ ξ (hξ : ξ ∈ K) (NP : ℕ) (c C : ℝ), 0 < c → 0 < C →
      ∀ p : W.weights → ℝ,
      (∀ w : W.weights, HmsosTunedBulkNormalizationAt hb (coefficientRgMemSliceParameterRange F (hK hξ) β)
        w.val NP c C (p w)) →
      ∀ U : Set (ℝ × ℝ), Convex ℝ U → U ⊆ interior (coefficientRgLogLiquidCoordinates '' W.weights) →
      ∃ data : CoefficientRgCanonicalPressureTailData (F.slice β) hb
        (coefficientRgMemSliceParameterRange F (hK hξ) β) U NP,
        (∀ u hu, data.weights u hu ∈ W.weights) ∧
        data.pressure_error_constant ≤ |Real.log c| + |Real.log C| := by
  classical
  obtain ⟨κ, hκ, rE, CE, _, _, β₀, hβ₀, hW⟩ :=
    coefficientRgCanonicalCylinderComparison_of_scopedLawOn hlocal W
  refine ⟨β₀, hβ₀, fun β hβle hb hcofinal ξ hξ NP c C hc hC p hn U hconv hsub => ?_⟩
  let D := F.slice β
  let hξ' := coefficientRgMemSliceParameterRange F (hK hξ) β
  let H := max 1 D.shapeConstant
  have hshape (T : RGTorusShape) (hT : T ∈ D.tori) : rgTorusShapeNorm T ≤ H :=
    (D.bounded_shape T hT).trans (le_max_right ..)
  obtain ⟨T, hT, hscale, hi⟩ := coefficientRgCofinalTori_with_injectiveNeighbors hshape hcofinal
  let hne (k : ℕ+) := rgTorusPerfectEdgeMatching_nonempty (T k)
  obtain ⟨Ncan, hν⟩ := hW β hβle hb
  have hlaw (w : W.weights) := hν hcofinal ξ hξ w.val w.property
  let ν (w : W.weights) := (hlaw w).choose
  refine coefficientRgCanonicalPressureChart_of_normalization_and_uniformOneEdgeLimits hb hξ' W
    (zero_lt_one.trans_le (le_max_left ..)) hc hC p hn T hT (fun k => hshape _ (hT k)) hne hscale
    ν (fun w => (hlaw w).choose_spec.2.1) ?_ hconv hsub
  intro i _
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let S : Finset HexVertex := {blackVertex (0, 0)}
  let η : S → Fin 3 := fun _ => i
  let E := coefficientRgCylinderSourceEdges S η
  have hs : Tendsto (fun k => ((T k).scale : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hscale
  let err (k : ℕ+) := (2 : ℝ) ^ E.card * (CE E * Real.rpow ((T k).scale : ℝ) (-κ)) /
    (Real.exp (rE E / 2) - 1) ^ E.card
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, Real.rpow_eq_pow, Function.comp_apply, mul_zero, zero_div] using
      ((((tendsto_rpow_neg_atTop hκ).comp hs).const_mul (CE E)).const_mul
        ((2 : ℝ) ^ E.card)).div_const ((Real.exp (rE E / 2) - 1) ^ E.card)
  filter_upwards [herr.eventually_lt_const hε, hscale.eventually_ge_atTop (Ncan E)] with k hk hsize w
  have hbound := (hlaw w).choose_spec.2.2.canonical T hT hscale hi hne S η k hsize
  have he : {M : PlaneHoneycombMatching | ∀ v : S, M.val v.val = η v} =
      {M | M.val (blackVertex (0, 0)) = i} := by
    ext M
    simp [S, η, Subtype.forall]
  rw [he] at hbound
  rw [dist_comm, Real.dist_eq, lozengeOrientationDensity]
  exact hbound.trans_lt hk

/-- Choose the compact liquid weight set and the convex pressure neighborhoods
around the free slope coordinates. Admissibility supplies cofinal tori at
each admitted slope. The neighborhoods have one radius before temperature
and retain all chart weights in the common compact set (Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalPressureNearSlopes_of_scopedLawOn_and_normalization
    (F : Weak51.Family) (hF : Weak51.Admissible F)
    (hlocal : CoefficientRgCanonicalLawAtRateScopedOn F.D F.K F.range (1 / 2)) :
    ∃ (W : CoefficientRgCompactLiquidWeightSet) (r : ℝ), 0 < r ∧
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (hb : β ∈ (F.D.slice β).betaRange)
      (θ : F.K) (NP : ℕ) (c C : ℝ), 0 < c → 0 < C →
      let hξ := coefficientRgSlopeMemSlice F.range θ.property β
      ∀ p : W.weights → ℝ,
      (∀ w : W.weights, HmsosTunedBulkNormalizationAt hb hξ w.val NP c C (p w)) →
      let center := coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights
        (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hF.1.2 _ θ.property)))
      let U := Metric.closedBall center r
      IsCompact U ∧ ∃ data : CoefficientRgCanonicalPressureTailData (F.D.slice β) hb hξ U NP,
        (∀ u hu, data.weights u hu ∈ W.weights) ∧
        data.pressure_error_constant ≤ |Real.log c| + |Real.log C| := by
  obtain ⟨W, r, hr, hweights⟩ := coefficientRgCompactLiquidWeightSet_and_chart_near_slopes F.K hF.1
  obtain ⟨β₁, hβ₁, hP⟩ := coefficientRgCanonicalPressureChart_of_scopedLawOn_and_normalization W hlocal
  obtain ⟨β₂, hβ₂⟩ := eventually_atTop.mp
    (coefficientRgSelectedSectorSequence_nonempty_of_containsDiagonalTori hF.2.2.2)
  refine ⟨W, r / 2, half_pos hr, max β₁ β₂, hβ₁.trans_le (le_max_left ..), ?_⟩
  intro β hβ hb θ NP c C hc hC hξ p hn center U
  have hpos := hF.1.2 θ.val θ.property
  obtain ⟨Q⟩ := hβ₂ β ((le_max_right ..).trans hβ) θ.property hpos.1 hpos.2
  let T (k : ℕ+) := coefficientRgSelectedDiagonalTorus (F.D.slice β)
    (Q.period k) (Q.firstWinding k) (Q.secondWinding k) (Q.member k)
  have hT (k : ℕ+) : T k ∈ (F.D.slice β).tori :=
    coefficientRgSelectedDiagonalTorus_mem _ _ _ _ (Q.member k)
  have hs : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop := by
    simpa only [T, coefficientRgSelectedDiagonalTorus_scale] using Q.cofinal
  have hU : U ⊆ interior (coefficientRgLogLiquidCoordinates '' W.weights) :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans
      (Metric.ball_subset_interior_closedBall.trans (interior_mono (hweights θ).2))
  exact ⟨isCompact_closedBall _ _, hP β ((le_max_left ..).trans hβ) hb ⟨T, hT, hs⟩
    θ.val θ.property NP c C hc hC p hn U (convex_closedBall _ _) hU⟩

end TiltedIsing.Impl.RG
