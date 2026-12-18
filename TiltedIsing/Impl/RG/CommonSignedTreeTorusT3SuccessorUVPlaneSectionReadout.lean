-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneSectionOrders
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionDegreeRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialRawDegrees

/-! # The complete finite plane field readback at each correction order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann
open scoped FirstSourceGaussianBanach

private theorem correctionOrderRaw_nil_polynomial
    {p : Fin 2 → ℝ × ℝ} (V : Finset Pt) (cut r : ℕ)
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hcut : Fintype.card (JetLeg × V) ≤ 2 * cut)
    (hK : ∀ n (a : Fin n → JetLeg) (x : Fin n → Pt),
      2 * cut < n → vacuumPlanarSpatialRestrict V U [] n a x = 0) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    vacuumPlanarSpatial_rawPolynomial V (2 * cut) ix
        (vacuumPlanarSpatial_correctionOrderRaw g (vacuumPlanarSpatialRestrict V U) [] r) =
      vacuumPlanarSpatial_positivePart m
        (firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries E
            (vacuumPlanarSpatial_rawPolynomial V (2 * cut) ix (U []))) (r + 1)) := by
  intro C E
  let f : ℂ → Raw := fun _ => U []
  let direction : CoefficientRgEdge → ℂ := fun _ => 0
  let T := vacuumPlanarSpatialTaylorInput f direction 0
  have hn (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) : T [] n a x = U [] n a x := by
    simp [T, f, vacuumPlanarSpatialTaylorInput, sourceDirectionalDerivative]
  have hT : ∀ w n (a : Fin n → JetLeg) (x : Fin n → Pt),
      2 * cut < n → vacuumPlanarSpatialRestrict V T w n a x = 0 := by
    intro w n a x h
    cases w with
    | nil => simpa only [vacuumPlanarSpatialRestrict, hn] using hK n a x h
    | cons e es =>
      simp [T, direction, vacuumPlanarSpatialRestrict, vacuumPlanarSpatialTaylorInput,
        sourceDirectionalDerivative]
  have h := vacuumPlanarSpatial_orderTaylor_eq_correctionOrderRaw_of_cutoff g V cut ix r hcut
    [] f 0 direction (fun _ _ _ => analyticAt_const) hT
  have hRestrict : vacuumPlanarSpatialRestrict V T [] = vacuumPlanarSpatialRestrict V U [] := by
    funext n a x
    simp only [vacuumPlanarSpatialRestrict, hn]
  have hEq (r : ℕ) :
      vacuumPlanarSpatial_correctionOrderRaw g (vacuumPlanarSpatialRestrict V T) [] r =
        vacuumPlanarSpatial_correctionOrderRaw g (vacuumPlanarSpatialRestrict V U) [] r := by
    funext n a x
    unfold vacuumPlanarSpatial_correctionOrderRaw allocate
    simp only [subword, List.length_nil, List.ofFn_zero, List.filterMap_nil, hRestrict]
  rw [hEq] at h
  simpa only [List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    iteratedFDeriv_zero_apply, f] using h.symm

/-- In the exterior polynomial of a complete plane section the three native
field branches give the positive (vacuum-subtracted) Gaussian logarithm
through the selected order. The input is the actual ordered polynomial on
the section. The degree bound follows from alternation on that section. -/
theorem uvPlaneCorrectionSection_polynomial_eq_logOrders_of_alternating
    {p : Fin 2 → ℝ × ℝ} (V : Finset Pt) (cut R : ℕ)
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hcut : Fintype.card (JetLeg × V) ≤ 2 * cut)
    (hAlt : ∀ n (a : Fin n → JetLeg) (x : Fin n → Pt),
      jetKernelOneStepAlternating (vacuumPlanarSpatialRestrict V U [] n) a x =
        vacuumPlanarSpatialRestrict V U [] n a x) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    let K := (uvPlaneCorrectionSection V cut R).field g (vacuumPlanarSpatialRestrict V U) []
    vacuumPlanarSpatial_rawPolynomial V (2 * cut) ix K =
      ∑ r ∈ Finset.range (R + 1), vacuumPlanarSpatial_positivePart m
        (firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries E
            (vacuumPlanarSpatial_rawPolynomial V (2 * cut) ix (U []))) (r + 1)) := by
  intro C E K
  have hK (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (h : 2 * cut < n) :
      vacuumPlanarSpatialRestrict V U [] n a x = 0 :=
    vacuumPlanarSpatial_restrictedRaw_eq_zero_of_card_lt V U [] (lt_of_le_of_lt hcut h)
      a x (hAlt n a x)
  calc
    _ = ∑ r ∈ Finset.range (R + 1), vacuumPlanarSpatial_rawPolynomial V (2 * cut) ix
          (vacuumPlanarSpatial_correctionOrderRaw g (vacuumPlanarSpatialRestrict V U) [] r) := by
      unfold vacuumPlanarSpatial_rawPolynomial
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      obtain ⟨hn, he⟩ := (Finset.mem_filter.mp w.1.property).2
      have hncut := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp w.1.property).1)
      dsimp only [K]
      rw [uvPlaneCorrectionSection_field_eq_orderSum_of_supported V cut R g U hn he hncut
        (fun i => (w.2 i).1) (fun i => (w.2 i).2.val) (fun i => (w.2 i).2.property) (hAlt _ _ _) hK]
      rw [Finset.mul_sum, Finset.sum_smul]
    _ = _ := Finset.sum_congr rfl fun r _ => correctionOrderRaw_nil_polynomial V cut r g U ix hcut hK

end TiltedIsing.Impl.RG.Packet3
