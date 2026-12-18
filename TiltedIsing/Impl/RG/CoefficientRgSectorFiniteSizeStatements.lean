-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.RG.CoefficientRgStatementsTuning

/-! # Canonical local convergence and pressure with finite-volume cutoffs -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer Filter Topology

/-- Law projection of `thm:canonical-local-limit` (Theorem 5.39 [`thm:canonical-local-limit`]).
The response constants and radii are uniform on the compact liquid weight
set (§5.5.2 [`sec:finite-volume-sources`]). The cutoff depends on temperature and the finite source
set (§5.5.2 [`sec:finite-volume-sources`]). The same law and response serve every cofinal sequence. -/
def CoefficientRgCanonicalLawAtRate (F : TemperatureIndexedFamily (ℝ × ℝ)) (κ : ℝ) : Prop :=
  ∀ W : CoefficientRgCompactLiquidWeightSet,
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
    ∃ rE CE : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < rE E) ∧ (∀ E, 0 < CE E) ∧
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (hβ : β ∈ (F.slice β).betaRange) →
      ∃ Ncan : Finset CoefficientRgEdge → ℕ,
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange),
      ∀ w ∈ W.weights,
      ∃ ν : StationaryErgodicLozengeLaw,
        HmsosMixingLozengeLaw ν ∧
        CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
          (coefficientRgMemSliceParameterRange F hξ β) w ν ∧
        ∃ response : CoefficientRgBulkSourceResponseData ν,
          response.C ≤ Cr ∧ s₀ ≤ response.s₀ ∧
          ∀ E : Finset CoefficientRgEdge,
            rE E ≤ (response.sourceFunctional E).radius ∧
            ∀ (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ (F.slice β).tori),
              Tendsto (fun k : ℕ+ => ((T k).scale : ℕ)) atTop atTop →
              ∃ hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)),
                (∀ (S : Finset HexVertex)
                    (η : {v : HexVertex // v ∈ S} → Fin 3),
                  Tendsto (fun k : ℕ+ =>
                    coefficientRgCanonicalCylinderMass
                      (coefficientRgCanonicalLaw (F.slice β) hβ
                        (coefficientRgMemSliceParameterRange F hξ β) (T k) (hT k) w (hne k))
                      S η) atTop
                    (𝓝 (ν.measure.real {M : PlaneHoneycombMatching |
                      ∀ v : {v : HexVertex // v ∈ S}, M.val v.1 = η v}))) ∧
                ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ rE E →
                  ∀ k : ℕ+, Ncan E ≤ ((T k).scale : ℕ) →
                    ‖coefficientRgCanonicalSourceMgf (F.slice β) hβ
                        (coefficientRgMemSliceParameterRange F hξ β) (T k)
                        (hT k) w (hne k) E A -
                      Complex.exp ((response.sourceFunctional E).limit A)‖ ≤
                      CE E * Real.rpow ((T k).scale : ℝ) (-κ)

/-- Pressure and gradient on the specified compact convex liquid chart
(Lemma 5.43 [`lem:pressure-equal-density`]). The empty-source normalization estimate applies from
the cutoff `NP` (§5.5.2 [`sec:finite-volume-sources`]; the proof of Lemma 5.43 [`lem:pressure-equal-density`]). At every size the log
partition is the actual log partition in the gauge `a = 1`. -/
structure CoefficientRgCanonicalPressureTailData
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (U : Set (ℝ × ℝ)) (NP : ℕ) where
  weights : (u : ℝ × ℝ) → u ∈ U → LiquidHoneycombWeights
  weights_coordinates : ∀ (u : ℝ × ℝ) (hu : u ∈ U),
    coefficientRgLogLiquidCoordinates (weights u hu) = u
  law : (u : ℝ × ℝ) → u ∈ U → StationaryErgodicLozengeLaw
  pressure : ℝ × ℝ → ℝ
  pressure_convex : ConvexOn ℝ U pressure
  pressure_contDiff : ContDiffOn ℝ 1 pressure U
  partitionLog : (T : RGTorusShape) → T ∈ F.tori →
    (u : ℝ × ℝ) → u ∈ U → ℝ
  pressure_error_constant : ℝ
  pressure_error_constant_nonneg : 0 ≤ pressure_error_constant
  pressure_asymptotic : ∀ (T : RGTorusShape) (hT : T ∈ F.tori)
      (u : ℝ × ℝ) (hu : u ∈ U), NP ≤ (T.scale : ℕ) →
    |partitionLog T hT u hu - coefficientRgCanonicalVolume T * pressure u| ≤
      pressure_error_constant
  partitionLog_eq_actual : ∀ (T : RGTorusShape) (hT : T ∈ F.tori)
      (u : ℝ × ℝ) (hu : u ∈ U),
    partitionLog T hT u hu =
      coefficientRgCanonicalLogPartitionAGauge F hβ hξ T hT (weights u hu)
  gradient_density : ∀ (u : ℝ × ℝ) (hu : u ∈ U),
    fderiv ℝ pressure u (1, 0) =
        lozengeOrientationDensity (law u hu) 1 ∧
      fderiv ℝ pressure u (0, 1) =
        lozengeOrientationDensity (law u hu) 0
  canonical_limit : ∀ (u : ℝ × ℝ) (hu : u ∈ U),
    CoefficientRgCanonicalInfiniteVolumeLaw F hβ hξ (weights u hu) (law u hu)

end TiltedIsing.Impl.RG

end
