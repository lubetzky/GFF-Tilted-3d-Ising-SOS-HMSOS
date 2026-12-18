-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldActivityNilpotent
public import TiltedIsing.Impl.Grassmann.ExpAdd
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldActivityCentering
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityCentered
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # Absolute activity convergence from the finite torus vacuum series -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann PowerSeries
open scoped FirstSourceGaussianBanach

private theorem physicalActivity_logNormMass_le_of_augmentation
    {S : Type*} [NormedRing S] [NormOneClass S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (ε : S →ₐ[ℂ] ℂ) (d : ℕ)
    (hNil : ∀ f : PowerSeries S, (∀ n, ε (PowerSeries.coeff n f) = 0) → f^(d+1) = 0)
    (f : PowerSeries S) (hf : PowerSeries.coeff 0 f = 1)
    (hMoment : Summable (fun n => ‖PowerSeries.coeff n f‖))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMomentMass : (∑' n, ‖PowerSeries.coeff n f‖) ≤ A)
    (hScalar : Summable (fun n => ‖ε (firstSourceOrdinaryLogCoefficient f n)‖))
    (hScalarMass : (∑' n, ‖ε (firstSourceOrdinaryLogCoefficient f n)‖) ≤ B) :
    let g := fun n => ‖firstSourceOrdinaryLogCoefficient f n‖
    Summable g ∧ (∑' n, g n) ≤
      B + ∑ r ∈ Finset.range (d+1),
        ‖(((-1 : ℂ)^(r-1))/(r : ℂ))‖ * (Real.exp B * A + 1)^r := by
  intro g
  let π : S →ₐ[ℂ] S := (Algebra.ofId ℂ (S)).comp ε
  have hπ (a b : S) : Commute (π a) b := by
    change Commute (algebraMap ℂ (S) (ε a)) b
    exact Algebra.commutes (ε a) b
  have hπ' (a : S) : π a = ε a • 1 := by
    change algebraMap ℂ (S) (ε a) = ε a • 1
    exact Algebra.algebraMap_eq_smul_one _
  let L := firstSourceOrdinaryLogSeries f
  let M := PowerSeries.map π.toRingHom L
  let N := vacuumPlanarSpatial_activityExp (-M) * f
  have hL : PowerSeries.coeff 0 L = 0 := firstSourceOrdinaryLogSeries_zero f
  have hM (n : ℕ) : PowerSeries.coeff n M = π (firstSourceOrdinaryLogCoefficient f n) := by
    simp only [M,L,firstSourceOrdinaryLogSeries,PowerSeries.coeff_mk,PowerSeries.coeff_map,AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  have hm (n : ℕ) : ‖PowerSeries.coeff n M‖ =
      ‖ε (firstSourceOrdinaryLogCoefficient f n)‖ := by
    rw [hM, hπ', norm_smul, norm_one, mul_one]
  have hsM := hScalar.congr (fun n => (hm n).symm)
  have hmNeg (n : ℕ) : ‖PowerSeries.coeff n (-M)‖ =
      ‖ε (firstSourceOrdinaryLogCoefficient f n)‖ := by
    rw [map_neg, norm_neg, hm]
  have hNeg := hScalar.congr (fun n => (hmNeg n).symm)
  have hExp := physicalActivityExp_normMass_le (-M) hNeg
  have hProd := physicalActivityProduct_normMass_le _ f hExp.1 hMoment
  have hNormN : Summable (fun n => ‖PowerSeries.coeff n N‖) := hProd.1
  have hNMass : (∑' n, ‖PowerSeries.coeff n N‖) ≤ Real.exp B * A := by
    have hNegMass : (∑' n, ‖PowerSeries.coeff n (-M)‖) ≤ B :=
      (tsum_congr hmNeg).trans_le hScalarMass
    exact hProd.2.trans (mul_le_mul (hExp.2.trans (Real.exp_le_exp.mpr hNegMass)) hMomentMass
      (tsum_nonneg (fun _ => norm_nonneg _)) (Real.exp_nonneg _))
  have hCenter := physicalActivity_centeredLog_eq_normalized π hπ f hf
  have hZero (n : ℕ) : ε (PowerSeries.coeff n (N-1)) = 0 := by
    have hPL : vacuumPlanarSpatial_activityExp (L-M) = N := by
      rw [← hCenter.2, vacuumPlanarSpatial_activityExp_logSeries N hCenter.1]
    have hCancel (k : ℕ) : ε (PowerSeries.coeff k (L-M)) = 0 := by
      rw [map_sub, map_sub, hM, show PowerSeries.coeff k L = firstSourceOrdinaryLogCoefficient f k from by
        simp only [L, firstSourceOrdinaryLogSeries, PowerSeries.coeff_mk]]
      change ε (firstSourceOrdinaryLogCoefficient f k) -
        ε (algebraMap ℂ S (ε (firstSourceOrdinaryLogCoefficient f k))) = 0
      simp only [ε.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hMap : PowerSeries.map π.toRingHom (L-M) = 0 := by
      ext k
      rw [PowerSeries.coeff_map, map_zero]
      change algebraMap ℂ S (ε (PowerSeries.coeff k (L-M))) = 0
      rw [hCancel, map_zero]
    have hNormOne : PowerSeries.map π.toRingHom N = 1 := by
      rw [← hPL, ← vacuumPlanarSpatial_activityExp_map, hMap, physicalActivityExp_zero]
    have hε := congrArg ε (congrArg (PowerSeries.coeff n) hNormOne)
    rw [PowerSeries.coeff_map] at hε
    change ε (algebraMap ℂ S (ε (PowerSeries.coeff n N))) = ε (PowerSeries.coeff n 1) at hε
    simp only [ε.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hε
    rw [map_sub, map_sub, hε, sub_self]
  have hsOne : Summable (fun n => ‖PowerSeries.coeff n (1 : PowerSeries S)‖) :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => by
      have hn' : n ≠ 0 := fun h => hn (Finset.mem_singleton.mpr h)
      simp only [PowerSeries.coeff_one, if_neg hn', norm_zero])
  have hOneMass : (∑' n, ‖PowerSeries.coeff n (1 : PowerSeries S)‖) = 1 := by
    simp only [PowerSeries.coeff_one, apply_ite norm, norm_one, norm_zero, tsum_ite_eq]
  have hDiff (n : ℕ) : ‖PowerSeries.coeff n (N-1)‖ ≤
      ‖PowerSeries.coeff n N‖ + ‖PowerSeries.coeff n (1 : PowerSeries (S))‖ := by
    rw [map_sub]
    exact norm_sub_le _ _
  have hsDiff := (hNormN.add hsOne).of_nonneg_of_le (fun _ => norm_nonneg _) hDiff
  have hDMass : (∑' n, ‖PowerSeries.coeff n (N-1)‖) ≤ Real.exp B * A + 1 := by
    apply (hsDiff.tsum_le_tsum hDiff (hNormN.add hsOne)).trans
    rw [hNormN.tsum_add hsOne, hOneMass]
    exact add_le_add hNMass le_rfl
  have hLog := physicalActivity_logNormMass_le_of_nilpotent N hCenter.1 d (hNil (N-1) hZero) hsDiff
  have hLogSummable : Summable (fun n => ‖firstSourceOrdinaryLogCoefficient N n‖) := hLog.1
  have hAdd (n : ℕ) : g n ≤ ‖PowerSeries.coeff n M‖ + ‖firstSourceOrdinaryLogCoefficient N n‖ := by
    have hh := congrArg (PowerSeries.coeff n) hCenter.2
    change PowerSeries.coeff n (firstSourceOrdinaryLogSeries N) = PowerSeries.coeff n (L-M) at hh
    rw [map_sub] at hh
    have hL := sub_eq_iff_eq_add.mp hh.symm
    rw [add_comm] at hL
    simp only [L,firstSourceOrdinaryLogSeries,PowerSeries.coeff_mk] at hL
    unfold g
    rw [hL]
    exact norm_add_le _ _
  have hs := (hsM.add hLogSummable).of_nonneg_of_le (fun _ => norm_nonneg _) hAdd
  refine ⟨hs, (hs.tsum_le_tsum hAdd (hsM.add hLogSummable)).trans ?_⟩
  rw [hsM.tsum_add hLogSummable, tsum_congr hm]
  apply add_le_add hScalarMass (hLog.2.trans _)
  exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _)) hDMass _) (norm_nonneg _)

/-- The absolute log mass on a fixed exterior carrier follows from
the entire moment series and the absolute scalar log mass. Removing
the scalar leaves a nilpotent formal series of bounded degree. This
bound is for resummation at a fixed grid. -/
theorem physicalActivity_logNormMass_le_of_scalar
    {d : ℕ} (f : PowerSeries (Algebra d)) (hf : PowerSeries.coeff 0 f = 1)
    (hMoment : Summable (fun n => ‖PowerSeries.coeff n f‖))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMomentMass : (∑' n, ‖PowerSeries.coeff n f‖) ≤ A)
    (hScalar : Summable (fun n => ‖grassmannScalarPart d (firstSourceOrdinaryLogCoefficient f n)‖))
    (hScalarMass : (∑' n, ‖grassmannScalarPart d (firstSourceOrdinaryLogCoefficient f n)‖) ≤ B) :
    let g := fun n => ‖firstSourceOrdinaryLogCoefficient f n‖
    Summable g ∧ (∑' n, g n) ≤
      B + ∑ r ∈ Finset.range (Module.finrank ℂ (GeneratorSpace d)+1),
        ‖(((-1 : ℂ)^(r-1))/(r : ℂ))‖ * (Real.exp B * A + 1)^r := by
  let ε : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have hε (a : Algebra d) : ε a = grassmannScalarPart d a := by
    rw [grassmannScalarPart_eq_augmentation]
    rfl
  have hNorm (n : ℕ) : ‖ε (firstSourceOrdinaryLogCoefficient f n)‖ =
      ‖grassmannScalarPart d (firstSourceOrdinaryLogCoefficient f n)‖ :=
    congrArg (fun t : ℂ => ‖t‖) (hε _)
  exact @physicalActivity_logNormMass_le_of_augmentation (Algebra d)
    (FirstSourceGaussianBanach.externalRing d) (FirstSourceGaussianBanach.externalOne d)
    (FirstSourceGaussianBanach.externalAlgebra d) (FirstSourceGaussianBanach.externalComplete d) ε _
    (fun P hP => physicalActivity_pow_eq_zero_of_zeroAugmentation P hP) f hf hMoment A B hA hB hMomentMass
    (hScalar.congr fun n => (hNorm n).symm) ((tsum_congr hNorm).trans_le hScalarMass)

end TiltedIsing.Impl.RG.Packet3

