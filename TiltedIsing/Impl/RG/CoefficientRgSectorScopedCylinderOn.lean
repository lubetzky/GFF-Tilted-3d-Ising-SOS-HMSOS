-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalLawAtRateScopedOn
public import TiltedIsing.Impl.RG.CoefficientRgSectorUniformCylinder
import TiltedIsing.Impl.RG.CoefficientRgSectorCanonicalResponse
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform cylinder comparisons on cofinal slices -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer MeasureTheory Filter Topology

/-- The comparison constants are uniform in the compact liquid weight set.
At each cold slice the comparison needs a single cofinality witness
(the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem coefficientRgCanonicalCylinderComparison_of_scopedLawOn
    {F : TemperatureIndexedFamily (ℝ × ℝ)}
    {K : Set (ℝ × ℝ)} {hK : K ⊆ F.parameterRange}
    (hlocal : CoefficientRgCanonicalLawAtRateScopedOn F K hK (1 / 2))
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ κ : ℝ, 0 < κ ∧
    ∃ (rE CE : Finset CoefficientRgEdge → ℝ), (∀ E, 0 < rE E) ∧ (∀ E, 0 < CE E) ∧
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∃ Ncan : Finset CoefficientRgEdge → ℕ,
      (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.slice β).tori) ∧
        Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
      ∀ ξ (hξ : ξ ∈ K), ∀ w ∈ W.weights,
        ∃ ν : StationaryErgodicLozengeLaw,
          HmsosMixingLozengeLaw ν ∧
          CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
            (coefficientRgMemSliceParameterRange F (hK hξ) β) w ν ∧
          CoefficientRgCanonicalCylinderComparisonAt hβ
            (coefficientRgMemSliceParameterRange F (hK hξ) β) w ν rE CE Ncan κ := by
  let κ : ℝ := 1 / 2
  have hκ : 0 < κ := by norm_num [κ]
  obtain ⟨_, _, _, _, rE, CE, hrE, hCE, β₀, hβ₀, hβW⟩ := hlocal W
  refine ⟨κ, hκ, rE, CE, hrE, hCE, β₀, hβ₀, fun β hβle hβ => ?_⟩
  obtain ⟨Ncan, hβW⟩ := hβW β hβle hβ
  refine ⟨Ncan, fun hcofinal ξ hξ w hw => ?_⟩
  obtain ⟨ν, hmix, hν, R', _, _, hresp⟩ := hβW hcofinal ξ hξ w hw
  have hcmp : ∀ (U : ℕ+ → RGTorusShape) (hU : ∀ k, U k ∈ (F.slice β).tori),
      Tendsto (fun k => ((U k).scale : ℕ)) atTop atTop →
      (∀ k v, Function.Injective (quotientNeighbor (rgPeriodLattice (U k).basis) v)) →
      ∀ (T : RGTorusShape) (P : PMF (RGTorusPerfectEdgeMatching T)),
      (∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) →
      ∀ (S : Finset HexVertex) (η : S → Fin 3),
      let E := coefficientRgCylinderSourceEdges S η
      ∀ (R : CoefficientRgBulkSourceResponseData ν) (t a : ℝ),
        0 < t → t < rE E → t < (R.sourceFunctional E).radius →
        (∀ A, ‖A‖ ≤ t → ‖coefficientRgPMFSourceMgf P E A -
          Complex.exp ((R.sourceFunctional E).limit A)‖ ≤ a) →
        |coefficientRgCanonicalCylinderMass P S η -
          ν.measure.real {M | ∀ v : S, M.val v.val = η v}| ≤
          (2 : ℝ) ^ E.card * a / (Real.exp t - 1) ^ E.card := by
    intro U hU hs hiU T P hiP S η
    dsimp only
    intro R t a ht htE htR hP
    let E := coefficientRgCylinderSourceEdges S η
    obtain ⟨hne, hc, hQ⟩ := (hresp E).2 U hU hs
    let Q (k : ℕ+) := coefficientRgCanonicalLaw (F.slice β) hβ
      (coefficientRgMemSliceParameterRange F (hK hξ) β) (U k) (hU k) w (hne k)
    have hs' : Tendsto (fun k => ((U k).scale : ℝ)) atTop atTop := by
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp hs
    have hb : Tendsto (fun k => CE E * Real.rpow ((U k).scale : ℝ) (-κ)) atTop (𝓝 0) := by
      simpa only [Real.rpow_eq_pow, mul_zero, Function.comp_apply] using
        ((tendsto_rpow_neg_atTop hκ).comp hs').const_mul (CE E)
    apply coefficientRgSectorCylinder_sub_limit_le_of_canonicalResponses P Q hiP hiU
      R R' S η ht hb htR (htE.trans_le (hresp E).1) hP _ (hc S η)
    filter_upwards [hs.eventually_ge_atTop (Ncan E)] with k hk
    intro A hA
    rw [show coefficientRgPMFSourceMgf (Q k) E A = _ from
        (coefficientRgCanonicalSourceMgf_eq_pmf (F.slice β) hβ
          (coefficientRgMemSliceParameterRange F (hK hξ) β) (U k) (hU k) w (hne k) E A).symm]
    exact hQ A (hA.trans htE.le) k hk

  refine ⟨ν, hmix, hν, ⟨?_, hcmp, ?_⟩⟩
  · intro ν' hν'
    exact coefficientRgCanonicalLaw_eq_of_cofinalCylinders hν'
      (fun U hU hs => by
        obtain ⟨hne, hc, _⟩ := (hresp ∅).2 U hU hs
        exact ⟨hne, hc⟩)
  · intro U hU hs hiU hne S η k
    dsimp only
    intro hk
    let E := coefficientRgCylinderSourceEdges S η
    obtain ⟨hne', _, hQ⟩ := (hresp E).2 U hU hs
    have ht : 0 < rE E / 2 := half_pos (hrE E)
    have htE : rE E / 2 < rE E := half_lt_self (hrE E)
    apply hcmp U hU hs hiU (U k)
      (coefficientRgCanonicalLaw (F.slice β) hβ
        (coefficientRgMemSliceParameterRange F (hK hξ) β) (U k) (hU k) w (hne k))
      (hiU k) S η R' _ _ ht htE (htE.trans_le (hresp E).1)
    intro A hA
    rw [← coefficientRgCanonicalSourceMgf_eq_pmf]
    exact hQ A (hA.trans htE.le) k hk

end TiltedIsing.Impl.RG
