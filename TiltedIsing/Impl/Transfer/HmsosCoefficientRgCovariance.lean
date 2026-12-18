-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.Transfer.HmsosHeightCovarianceLimitStatement
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgFourierCovariance
import TiltedIsing.Impl.Transfer.SosPhysicalSobolevSelfRoot

/-! # The coefficient-RG covariance on the HMSOS height carrier

Corollary 5.57 [`cor:height-covariance-limit`]. The law on rooted height functions is the pushforward
of the unconditioned matching law. Stationarity identifies its sitewise
mean with the density plane at every lattice site.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical ENNReal

noncomputable section

private theorem diagonalHeight_measurable :
    Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
  (continuous_pi fun x => hmsosMatchingHeight_continuous x).measurable

private theorem diagonalHeightMeasure_eq_map (L : StationaryErgodicLozengeLaw) :
    (hmsosDiagonalHeightLaw L : Measure _) =
      L.measure.map (fun M : PlaneHoneycombMatching => matchingHeight M) :=
  ProbabilityMeasure.toMeasure_map _

private theorem centeredHeight_eq (L : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (x : ℤ × ℤ) :
    coefficientRgCenteredHeight (hmsosDiagonalHeightLaw L) x (matchingHeight M) =
      quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) := by
  have hval : Measurable (fun h : ℤ × ℤ → ℤ => (h x : ℝ)) :=
    (measurable_of_countable fun z : ℤ => (z : ℝ)).comp (measurable_pi_apply x)
  have hmean := (positive_density_proper_lift_mean_slope L).2.2.2.1 (0, 0) x
  have hzero : meanDiagonalLift L (0, 0) = 0 := by
    unfold meanDiagonalLift
    have h : (fun M : PlaneHoneycombMatching => diagonalLiftHeight M (0, 0)) = 0 := by
      funext N
      simpa [diagonalPointOfHexCoord, matchingHeight_zero N] using diagonalLiftHeight_integer N 0
    rw [h]
    simp
  rw [show ((0, 0) : DiagonalPoint) + diagonalPointOfHexCoord x =
    diagonalPointOfHexCoord x from zero_add _] at hmean
  rw [hzero, (positive_density_proper_lift_mean_slope L).2.2.2.2.2] at hmean
  simp only [coefficientRgCenteredHeight, diagonalHeightMeasure_eq_map,
    integral_map diagonalHeight_measurable.aemeasurable hval.aestronglyMeasurable,
    quantitativeCoordinateChangeG, diagonalLiftHeight_integer]
  have he : (∫ N : PlaneHoneycombMatching, (matchingHeight N x : ℝ) ∂L.measure) =
      meanDiagonalLift L (diagonalPointOfHexCoord x) := by
    unfold meanDiagonalLift
    simp_rw [diagonalLiftHeight_integer]
  rw [he, hmean]
  simp only [diagonalPointOfHexCoord]
  ring

/-- Transport the exact RG logarithmic variance bound to the density-centered
diagonal lift at each lattice site (eq. (5.81) [`eq:logarithmic-height-variance`]). -/
theorem hmsosDiagonalHeightVariance_of_coefficientRgLogHeightVariance
    (L : StationaryErgodicLozengeLaw) (aStar : ℝ)
    (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw L) aStar AD Ld) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℤ × ℤ,
      |coordinateChangeGSecondMoment L (diagonalPointOfHexCoord x) -
        aStar / (Real.pi * |LinearMap.det AD.toLinearMap|) *
          Real.log (2 + ‖Ld (WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)])‖)| ≤ B := by
  obtain ⟨B, hB, hvar⟩ := h
  refine ⟨B, hB.le, fun x => ?_⟩
  have hm : Measurable (fun h : ℤ × ℤ → ℤ =>
      (coefficientRgCenteredHeight (hmsosDiagonalHeightLaw L) x h) ^ 2) :=
    (((measurable_of_countable fun z : ℤ => (z : ℝ)).comp
      (measurable_pi_apply x)).sub measurable_const).pow_const 2
  have hv := (hvar x).2
  rw [diagonalHeightMeasure_eq_map L, integral_map diagonalHeight_measurable.aemeasurable
    hm.aestronglyMeasurable] at hv
  simp_rw [centeredHeight_eq L] at hv
  have hx : (fun i : Fin 2 => if i = 0 then (x.1 : ℝ) else (x.2 : ℝ)) =
      ![(x.1 : ℝ), (x.2 : ℝ)] := by
    funext i
    fin_cases i <;> simp
  rw [hx] at hv
  simpa only [coordinateChangeGSecondMoment, sq_abs] using hv

private theorem diagonalTest_eq (L : StationaryErgodicLozengeLaw) (k : ℕ+)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (M : PlaneHoneycombMatching) :
    diagonalHeightCovarianceTest L k f M =
      TiltedIsing.testPairing (hmsosDiagonalHeightLaw L : Measure _) k f (matchingHeight M) := by
  unfold diagonalHeightCovarianceTest TiltedIsing.testPairing
  congr 1
  funext x
  rw [← centeredHeight_eq L M x]
  rfl

/-- Transport the RG convergence of second moments to the cellwise,
density-centered tests on the unconditioned matching law (Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem hmsosDiagonalTestCovariance_of_coefficientRgCovariance
    (L : StationaryErgodicLozengeLaw) (aStar : ℝ)
    (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw L) aStar AD Ld)
    (F G : HmsosSmoothTest) (hF : (∫ u, F.1 u) = 0) (hG : (∫ u, G.1 u) = 0) :
    (∀ k : ℕ+, Integrable (fun M => diagonalHeightCovarianceTest L k F.1 M *
      diagonalHeightCovarianceTest L k G.1 M) L.measure) ∧
    Tendsto (fun k : ℕ+ => ∫ M, diagonalHeightCovarianceTest L k F.1 M *
      diagonalHeightCovarianceTest L k G.1 M ∂L.measure) atTop
      (𝓝 (TiltedIsing.gffCovariance (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|))
        Ld F.1 G.1)) := by
  obtain ⟨hi, ht⟩ := h.2.2 F G hF hG
  refine ⟨fun k => ?_, ht.congr fun k => ?_⟩
  · have hk := hi k
    rw [diagonalHeightMeasure_eq_map L] at hk
    simpa only [← diagonalHeightMeasure_eq_map L, Function.comp_def, diagonalTest_eq] using
      (integrable_map_measure hk.aestronglyMeasurable diagonalHeight_measurable.aemeasurable).mp hk
  · have hk := hi k
    rw [diagonalHeightMeasure_eq_map L] at hk
    simpa only [← diagonalHeightMeasure_eq_map L, diagonalTest_eq] using
      integral_map diagonalHeight_measurable.aemeasurable hk.aestronglyMeasurable

private theorem testPairing_sub_const (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (h : ℤ × ℤ → ℤ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (a : ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfi : Integrable f) (hgi : Integrable g) :
    TiltedIsing.testPairing μ k (fun u => f u - a * g u) h =
      TiltedIsing.testPairing μ k f h - a * TiltedIsing.testPairing μ k g h := by
  obtain ⟨A, hA⟩ := hmsosTestCell_support k (tsupport f) hf.isCompact
  obtain ⟨B, hB⟩ := hmsosTestCell_support k (tsupport g) hg.isCompact
  unfold TiltedIsing.testPairing
  rw [tsum_eq_sum (s := A ∪ B), tsum_eq_sum (s := A ∪ B), tsum_eq_sum (s := A ∪ B),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [integral_sub hfi.integrableOn (hgi.const_mul a).integrableOn, integral_const_mul]
    ring
  all_goals
    intro x hx
    have hAn : x ∉ A := fun hmem => hx (Finset.mem_union_left B hmem)
    have hBn : x ∉ B := fun hmem => hx (Finset.mem_union_right A hmem)
    first
    | exact mul_eq_zero_of_right _ (hA f subset_closure x hAn)
    | exact mul_eq_zero_of_right _ (hB g subset_closure x hBn)
    | rw [integral_sub hfi.integrableOn (hgi.const_mul a).integrableOn, integral_const_mul]
      have ha := hA f subset_closure x hAn
      have hb := hB g subset_closure x hBn
      unfold hmsosTestCell at ha hb
      rw [ha, hb]
      simp

/-- The full covariance conclusion on the unconditioned matching law follows
from the three height-law clauses of the coefficient-RG covariance corollary. -/
theorem heightCovarianceLimit_of_coefficientRgCovariance
    (L : StationaryErgodicLozengeLaw) (aStar : ℝ)
    (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hparams : HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw L) aStar AD Ld)
    (hvar : CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw L) aStar AD Ld)
    (htight : CoefficientRgCenteredHeightTightness (hmsosDiagonalHeightLaw L)) :
    HeightCovarianceLimitStatement L aStar AD Ld := by
  refine ⟨hmsosDiagonalHeightVariance_of_coefficientRgLogHeightVariance L aStar AD Ld hvar,
    ?_, ?_⟩
  · intro F G hF hG
    obtain ⟨hi, hc⟩ := hmsosDiagonalTestCovariance_of_coefficientRgCovariance L aStar AD Ld
      hparams F G hF hG
    have hfourier :=
      diagonalHeightFourierCovariance_eq_gffCovariance aStar hparams.1.le AD Ld hparams.2.1 F G hF hG
    refine ⟨hi, ?_, hfourier⟩
    rw [hfourier]
    apply ((Complex.continuous_ofReal.tendsto _).comp hc).congr
    intro k
    simp only [Function.comp_apply, ← Complex.ofReal_mul, integral_complex_ofReal]
  · intro s hs η
    obtain ⟨X, hX, hK⟩ := htight s hs η
    have hm (k : ℕ+) : Measurable (X k) :=
      (hmsosRealizesTestPairing_continuous (X k) (hX k)).measurable
    refine ⟨fun k => X k ∘ matchingHeight,
      fun k => ((hm k).comp diagonalHeight_measurable).aemeasurable, ?_, ?_⟩
    · intro k M f
      rw [diagonalTest_eq]
      have hEq : ∀ j : HmsosFieldObservationTest,
          hmsosFieldObservationValue (X k (matchingHeight M)) j =
            TiltedIsing.testPairing (hmsosDiagonalHeightLaw L : Measure _) k
              (hmsosFieldObservationFunction j) (matchingHeight M) -
              (∫ u, hmsosFieldObservationFunction j u) *
                TiltedIsing.testPairing (hmsosDiagonalHeightLaw L : Measure _) k η.1.1
                  (matchingHeight M) := by
        intro j
        cases j with
        | inl f => exact (hX k _).1 f
        | inr p => exact (hX k _).2 p.1 p.2
      simp only [Function.comp_apply]
      rw [hEq]
      have hsupport : HasCompactSupport (hmsosFieldObservationFunction f) := by
        cases f with
        | inl f => exact f.2.2
        | inr p => exact hmsosRectangleSineTest_hasCompactSupport p.1 p.2
      have hint : Integrable (hmsosFieldObservationFunction f) := by
        cases f with
        | inl f => exact f.2.1.continuous.integrable_of_hasCompactSupport f.2.2
        | inr p => exact hmsosRectangleSineTest_integrable p.1 p.2
      exact (testPairing_sub_const _ _ _ _ _ _ hsupport η.1.2.2 hint
        (η.1.2.1.continuous.integrable_of_hasCompactSupport η.1.2.2)).symm
    · refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
      by_cases ht : ε = ∞
      · subst ε
        exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
      obtain ⟨K, hcompact, hmass⟩ := hK ε.toReal (ENNReal.toReal_pos hε.ne' ht)
      refine ⟨K, hcompact, ?_⟩
      rintro _ ⟨k, rfl⟩
      change L.measure.map (X k ∘ matchingHeight) Kᶜ ≤ ε
      rw [← Measure.map_map (hm k) diagonalHeight_measurable, ← diagonalHeightMeasure_eq_map L]
      have h := hmass k
      rw [ProbabilityMeasure.toMeasure_map] at h
      exact h.trans ENNReal.ofReal_toReal_le

end
end TiltedIsing.Impl.Transfer
end
