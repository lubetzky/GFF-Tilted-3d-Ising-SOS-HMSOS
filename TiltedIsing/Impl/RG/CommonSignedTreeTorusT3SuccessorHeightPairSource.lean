-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightPair

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer TiltedIsing.Impl.Height MeasureTheory

private instance decidablePairPartition (P : Finset (Finset (Fin 2))) :
    Decidable (IsCoefficientRgSetPartition P) := by
  unfold IsCoefficientRgSetPartition
  infer_instance

private theorem pairPartitions :
    ((Finset.univ : Finset (Finset (Finset (Fin 2)))).filter IsCoefficientRgSetPartition) =
      {{(Finset.univ : Finset (Fin 2))}, {{0}, {1}}} := by
  decide

private theorem edgeIndicator_eq_indicator (e : CoefficientRgEdge) :
    (fun M => coefficientRgEdgeIndicator M e) =
      ({M : PlaneHoneycombMatching | M.val (blackVertex e.1) = e.2} : Set _).indicator
        (fun _ => (1 : ℝ)) := by
  funext M
  simp [coefficientRgEdgeIndicator, Set.indicator]

private theorem edgeIndicator_expectation (ν : StationaryErgodicLozengeLaw)
    (e : CoefficientRgEdge) :
    (∫ M, coefficientRgEdgeIndicator M e ∂ν.measure) = lozengeOrientationDensity ν e.2 := by
  let A : Set PlaneHoneycombMatching := {M | M.val (blackVertex (0, 0)) = e.2}
  let B : Set PlaneHoneycombMatching := {M | M.val (blackVertex e.1) = e.2}
  have hA : MeasurableSet A := orientation_event_measurable _ _
  have hB : MeasurableSet B := orientation_event_measurable _ _
  have hpreimage : (Dimers.translatePlaneMatching (-e.1)) ⁻¹' A = B := by
    ext M
    simp [A, B, Dimers.translatePlaneMatching, translateHex, blackVertex,
      show (0, 0) + e.1 = e.1 from zero_add e.1]
  have hstat := ν.stationary_set e.1 A hA
  rw [hpreimage] at hstat
  rw [edgeIndicator_eq_indicator]
  change (∫ M, B.indicator (1 : PlaneHoneycombMatching → ℝ) M ∂ν.measure) = _
  rw [integral_indicator_one hB]
  exact congrArg ENNReal.toReal hstat

private theorem edgeIndicator_measurable (e : CoefficientRgEdge) :
    Measurable (fun M => coefficientRgEdgeIndicator M e) := by
  rw [edgeIndicator_eq_indicator]
  exact measurable_const.indicator (orientation_event_measurable _ _)

/-- The order-two law cumulant equals the centered edge pair, including
when the two occurrence labels name the same physical edge. -/
theorem packet8CenteredEdgePair_integral_eq_cumulant (ν : StationaryErgodicLozengeLaw)
    (e f : CoefficientRgEdge) :
    (∫ M, packet8CenteredEdgePair ν e f M ∂ν.measure) =
      coefficientRgEdgeCumulant ν 2 ![e, f] := by
  let hProbability : IsProbabilityMeasure ν.measure := ν.probability
  let I := fun M => coefficientRgEdgeIndicator M e
  let J := fun M => coefficientRgEdgeIndicator M f
  let r := lozengeOrientationDensity ν e.2
  let s := lozengeOrientationDensity ν f.2
  have hI : ∀ M, ‖I M‖ ≤ 1 := by
    intro M
    simp only [I, coefficientRgEdgeIndicator]
    split_ifs <;> norm_num
  have hJ : ∀ M, ‖J M‖ ≤ 1 := by
    intro M
    simp only [J, coefficientRgEdgeIndicator]
    split_ifs <;> norm_num
  have hi : Integrable I ν.measure :=
    (integrable_const (1 : ℝ)).mono' (edgeIndicator_measurable e).aestronglyMeasurable
      (ae_of_all _ hI)
  have hj : Integrable J ν.measure :=
    (integrable_const (1 : ℝ)).mono' (edgeIndicator_measurable f).aestronglyMeasurable
      (ae_of_all _ hJ)
  have hij : Integrable (fun M => I M * J M) ν.measure := by
    refine (integrable_const (1 : ℝ)).mono'
      ((edgeIndicator_measurable e).mul (edgeIndicator_measurable f)).aestronglyMeasurable
      (ae_of_all _ fun M => ?_)
    rw [norm_mul]
    simpa using mul_le_mul (hI M) (hJ M) (norm_nonneg _) zero_le_one
  have hraw (M : PlaneHoneycombMatching) : (if e = f then I M else I M * J M) = I M * J M := by
    split_ifs with h
    · subst f
      simp only [I, J, coefficientRgEdgeIndicator]
      split_ifs <;> norm_num
    · rfl
  have hpart (h : DecidablePred (@IsCoefficientRgSetPartition 2)) :
      @Finset.filter _ _ h Finset.univ = {{(Finset.univ : Finset (Fin 2))}, {{0}, {1}}} :=
    (@Finset.filter_congr_decidable _ _ _ h decidablePairPartition).trans pairPartitions
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hparts_ne : ({(Finset.univ : Finset (Fin 2))} : Finset _) ≠ {{0}, {1}} := by decide
  have hblocks_ne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have hlabels_ne : (0 : Fin 2) ≠ 1 := by decide
  have hcumulant : coefficientRgEdgeCumulant ν 2 ![e, f] =
      (∫ M, I M * J M ∂ν.measure) - (∫ M, I M ∂ν.measure) * (∫ M, J M ∂ν.measure) := by
    unfold coefficientRgEdgeCumulant
    rw [dite_eq_right (by decide : ¬ 2 = 0), hpart]
    rw [Finset.sum_pair hparts_ne, Finset.card_singleton, Finset.prod_singleton,
      Finset.card_pair_eq_two_iff.mpr hblocks_ne, Finset.prod_pair hblocks_ne]
    simp only [coefficientRgEdgeBlockMoment, huniv, Finset.prod_pair hlabels_ne,
      Finset.prod_singleton, show ![e, f] (0 : Fin 2) = e from rfl,
      show ![e, f] (1 : Fin 2) = f from rfl]
    norm_num [I, J]
    ring
  rw [hcumulant, show (∫ M, I M ∂ν.measure) = r from edgeIndicator_expectation ν e,
    show (∫ M, J M ∂ν.measure) = s from edgeIndicator_expectation ν f]
  change (∫ M, (if e = f then I M else I M * J M) - s * I M - r * J M + r * s
    ∂ν.measure) = _
  simp_rw [hraw]
  have hfirst : Integrable (fun M => I M * J M - s * I M) ν.measure :=
    hij.sub (hi.const_mul s)
  have hsecond : Integrable (fun M => I M * J M - s * I M - r * J M) ν.measure :=
    hfirst.sub (hj.const_mul r)
  rw [integral_add hsecond (integrable_const (r * s)),
    integral_sub hfirst (hj.const_mul r),
    integral_sub hij (hi.const_mul s), integral_const_mul, integral_const_mul,
    show (∫ M, I M ∂ν.measure) = r from edgeIndicator_expectation ν e,
    show (∫ M, J M ∂ν.measure) = s from edgeIndicator_expectation ν f]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- The shifted and phased increment pair equals the actual quadratic
source derivative of the selected law response. Repeated edges give
the same source direction in the two labeled derivative slots. -/
theorem packet8HeightPair_tested_eq_sourceDerivative (ν : StationaryErgodicLozengeLaw)
    (B : CoefficientRgBulkSourceResponseData ν)
    (p : HeightTestPlane) (x y : HexCoord) (i j : Fin 2)
    (E : Finset CoefficientRgEdge)
    (he : ∀ k, ![packet8HeightEdge x i, packet8HeightEdge y j] k ∈ E) :
    (∫ M, heightTestPhase p (x - y) *
      (heightTestPhase p (packet8HeightAnchor i - packet8HeightAnchor j) *
        ((packet8HeightIncrement ν M x i * packet8HeightIncrement ν M y j : ℝ) : ℂ))
        ∂ν.measure) =
      heightTestPhase p ((packet8HeightEdge x i).1 - (packet8HeightEdge y j).1) *
        iteratedFDeriv ℂ 2 (B.sourceFunctional E).limit 0
          (fun k => Pi.single ⟨![packet8HeightEdge x i, packet8HeightEdge y j] k, he k⟩ (1 : ℂ)) := by
  rw [packet8HeightPair_tested, integral_const_mul, integral_complex_ofReal,
    packet8CenteredEdgePair_integral_eq_cumulant, B.cumulant_eq 2 (by decide),
    B.coefficient_is_source_derivative E 2 (by decide)]

end TiltedIsing.Impl.RG

end
