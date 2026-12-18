-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityCentered
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldScalarActivity
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Transport of the primitive scalar moment across planar Gaussian stages -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A later linear Gaussian stage transports the scalar series removed
by centering the earlier connected orders. The earlier scalar factor
commutes with the fixed compensator, so the later stage may already
include multiplication by that compensator. All identities hold
coefficientwise at the primitive activity before any section limit. -/
theorem physicalT3_nativeUVPlanarCenteredMoment_transport
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (ε : A →ₐ[ℂ] ℂ) (E : A →ₗ[ℂ] B) (M : PowerSeries A)
    (hM : PowerSeries.coeff 0 M = 1) :
    let S := PowerSeries.map ε.toRingHom M
    let π := (Algebra.ofId ℂ A).comp ε
    let L := firstSourceOrdinaryLogSeries M
    let P := L - PowerSeries.map π.toRingHom L
    PowerSeries.mk (fun k => E (PowerSeries.coeff k M)) =
      PowerSeries.map (algebraMap ℂ B) S *
        PowerSeries.mk (fun k => E (PowerSeries.coeff k (vacuumPlanarSpatial_activityExp P))) := by
  intro S π L P
  have hCentral (a b : A) : Commute (π a) b :=
    Algebra.commutes (ε a) b
  have hFactor := vacuumPlanarSpatial_activityExp_centered_factor π hCentral M hM
  change PowerSeries.map π.toRingHom M * vacuumPlanarSpatial_activityExp P = M at hFactor
  ext n
  rw [PowerSeries.coeff_mk, ← hFactor, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [S, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  change E (algebraMap ℂ A (ε (PowerSeries.coeff i.1 M)) *
    PowerSeries.coeff i.2 (vacuumPlanarSpatial_activityExp P)) =
    algebraMap ℂ B (ε (PowerSeries.coeff i.1 M)) *
      E (PowerSeries.coeff i.2 (vacuumPlanarSpatial_activityExp P))
  simp only [← Algebra.smul_def, map_smul]

/-- Restoring a scalar series of constant coefficient one leaves the
positive exterior connected series unchanged, at each primitive order. -/
theorem physicalT3_nativeUVPlanarCenteredLog_eq_of_scalarSeries
    {B : Type*} [Ring B] [Algebra ℂ B] (ε : B →ₐ[ℂ] ℂ)
    (S : PowerSeries ℂ) (N : PowerSeries B)
    (hS : PowerSeries.coeff 0 S = 1) (hN : PowerSeries.coeff 0 N = 1) :
    let π := (Algebra.ofId ℂ B).comp ε
    let M := PowerSeries.map (algebraMap ℂ B) S * N
    let centered (F : PowerSeries B) :=
      firstSourceOrdinaryLogSeries F -
        PowerSeries.map π.toRingHom (firstSourceOrdinaryLogSeries F)
    centered M = centered N := by
  intro π M centered
  have hCentral (a b : B) : Commute (π a) b := Algebra.commutes (ε a) b
  have hM : PowerSeries.coeff 0 M = 1 := by
    change PowerSeries.coeff 0 (PowerSeries.map (algebraMap ℂ B) S * N) = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, hS, map_one, hN, mul_one]
  have hFixed : PowerSeries.map π.toRingHom (PowerSeries.map (algebraMap ℂ B) S) =
      PowerSeries.map (algebraMap ℂ B) S := by
    ext k
    simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact π.commutes _
  have hMap : PowerSeries.map π.toRingHom M =
      PowerSeries.map (algebraMap ℂ B) S * PowerSeries.map π.toRingHom N := by
    rw [show M = _ from rfl, map_mul, hFixed]
  have hUnitScalar : IsUnit (PowerSeries.map ε.toRingHom M) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, hM, map_one]
    exact isUnit_one
  have hUnit : IsUnit (PowerSeries.map π.toRingHom M) := by
    have hLift : PowerSeries.map π.toRingHom M =
        PowerSeries.map (algebraMap ℂ B) (PowerSeries.map ε.toRingHom M) := by
      ext k
      simp only [PowerSeries.coeff_map]
      rfl
    rw [hLift]
    exact hUnitScalar.map (PowerSeries.map (algebraMap ℂ B))
  have hMF := vacuumPlanarSpatial_activityExp_centered_factor π hCentral M hM
  have hNF := vacuumPlanarSpatial_activityExp_centered_factor π hCentral N hN
  change _ * vacuumPlanarSpatial_activityExp (centered M) = M at hMF
  change _ * vacuumPlanarSpatial_activityExp (centered N) = N at hNF
  have hExp := hUnit.mul_left_cancel (hMF.trans (show M =
      PowerSeries.map π.toRingHom M * vacuumPlanarSpatial_activityExp (centered N) by
    rw [hMap, mul_assoc, hNF]))
  apply activityExp_injective_of_coeff_zero _ _ hExp
  all_goals
    simp only [centered, map_sub, PowerSeries.coeff_map, firstSourceOrdinaryLogSeries_zero,
      map_zero, sub_zero]

/-- After the fixed Gaussian factor has been removed, the correction
logarithm can be formed directly from the exponentiated positive outer
logarithm at the same primitive activity. This preserves every
positive exterior coefficient of the original composition. -/
theorem physicalT3_nativeUVPlanarCenteredLog_transport
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (ε₀ : A →ₐ[ℂ] ℂ) (ε₁ : B →ₐ[ℂ] ℂ) (E : A →ₗ[ℂ] B)
    (hE : E 1 = 1) (M : PowerSeries A) (hM : PowerSeries.coeff 0 M = 1) :
    let π₀ := (Algebra.ofId ℂ A).comp ε₀
    let π₁ := (Algebra.ofId ℂ B).comp ε₁
    let L := firstSourceOrdinaryLogSeries M
    let P := L - PowerSeries.map π₀.toRingHom L
    let centered (F : PowerSeries B) :=
      firstSourceOrdinaryLogSeries F -
        PowerSeries.map π₁.toRingHom (firstSourceOrdinaryLogSeries F)
    let moment (F : PowerSeries A) := PowerSeries.mk (fun k => E (PowerSeries.coeff k F))
    centered (moment M) = centered (moment (vacuumPlanarSpatial_activityExp P)) := by
  intro π₀ π₁ L P centered moment
  let S := PowerSeries.map ε₀.toRingHom M
  let N := moment (vacuumPlanarSpatial_activityExp P)
  have hS : PowerSeries.coeff 0 S = 1 := by
    simp only [S, PowerSeries.coeff_map, hM, map_one]
  have hN : PowerSeries.coeff 0 N = 1 := by
    simp only [N, moment, PowerSeries.coeff_mk, vacuumPlanarSpatial_activityExp, Nat.zero_add,
      Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
      pow_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_one, one_smul, hE]
  have hTransport : moment M = PowerSeries.map (algebraMap ℂ B) S * N :=
    physicalT3_nativeUVPlanarCenteredMoment_transport ε₀ E M hM
  rw [hTransport]
  exact physicalT3_nativeUVPlanarCenteredLog_eq_of_scalarSeries ε₁ S N hS hN

end TiltedIsing.Impl.RG.Packet3
