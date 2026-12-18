-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityProduct
import Mathlib.Tactic

/-! # Removal of the scalar moment before the activity is evaluated -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PowerSeries

private theorem vacuumPlanarSpatial_activityExp_map
    {B : Type*} [Ring B] [Algebra ℂ B] (π : B →ₐ[ℂ] B) (f : PowerSeries B) :
    vacuumPlanarSpatial_activityExp (PowerSeries.map π.toRingHom f) =
      PowerSeries.map π.toRingHom (vacuumPlanarSpatial_activityExp f) := by
  ext n
  simp only [vacuumPlanarSpatial_activityExp, PowerSeries.coeff_map, PowerSeries.coeff_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_smul, ← map_pow]

/-- Formal centering removes precisely the scalar moment factor. This
identity uses no estimate on the scalar connected coefficients. -/
theorem vacuumPlanarSpatial_activityExp_centered_factor
    {B : Type*} [Ring B] [Algebra ℂ B] (π : B →ₐ[ℂ] B)
    (hπ : ∀ a b, Commute (π a) b) (f : PowerSeries B) (hf : PowerSeries.coeff 0 f = 1) :
    let L := firstSourceOrdinaryLogSeries f
    let M := PowerSeries.map π.toRingHom L
    PowerSeries.map π.toRingHom f * vacuumPlanarSpatial_activityExp (L-M) = f := by
  intro L M
  have hZero : PowerSeries.coeff 0 L = 0 := firstSourceOrdinaryLogSeries_zero f
  have hM : PowerSeries.coeff 0 M = 0 := by rw [show M = _ from rfl, PowerSeries.coeff_map, hZero, map_zero]
  have hP : PowerSeries.coeff 0 (L-M) = 0 := by rw [map_sub, hZero, hM, sub_zero]
  have hC : Commute M (L-M) := by
    change M * (L-M) = (L-M) * M
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    calc
      _ = ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.2 (L-M) * PowerSeries.coeff p.1 M := by
        apply Finset.sum_congr rfl
        intro p _
        rw [show M = _ from rfl, PowerSeries.coeff_map]
        exact hπ _ _
      _ = _ := by
        exact Finset.Nat.sum_antidiagonal_swap (n := n)
          (f := fun p => PowerSeries.coeff p.1 (L-M) * PowerSeries.coeff p.2 M)
  have hF := vacuumPlanarSpatial_activityExp_logSeries f hf
  have hMap : PowerSeries.map π.toRingHom f = vacuumPlanarSpatial_activityExp M :=
    (congrArg (PowerSeries.map π.toRingHom) hF.symm).trans
      (vacuumPlanarSpatial_activityExp_map π L).symm
  calc
    _ = vacuumPlanarSpatial_activityExp M * vacuumPlanarSpatial_activityExp (L-M) := by
      rw [hMap]
    _ = vacuumPlanarSpatial_activityExp (M+(L-M)) :=
      (vacuumPlanarSpatial_activityExp_add M (L-M) hM hP hC).symm
    _ = f := by rw [show M+(L-M)=L by abel]; exact hF

private theorem vacuumPlanarSpatial_activityExp_norm_summable
    {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (P : PowerSeries B) (h0 : PowerSeries.coeff 0 P = 0)
    (hP : Summable (fun n => ‖PowerSeries.coeff n P‖)) :
    Summable (fun n => ‖PowerSeries.coeff n (vacuumPlanarSpatial_activityExp P)‖) := by
  let co (n k : ℕ) := ((k.factorial : ℂ)⁻¹) • PowerSeries.coeff n (P^k)
  have hJoint : Summable (fun q : ℕ × ℕ => ‖co q.1 q.2‖) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr (firstSourceBanachSeries_exp_absolute P hP)
  have hAbs := (summable_prod_of_nonneg
    (f := fun q : ℕ × ℕ => ‖co q.1 q.2‖) (fun _ => norm_nonneg _)).mp hJoint
  apply hAbs.2.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  have hn : (∑' k, co n k) = PowerSeries.coeff n (vacuumPlanarSpatial_activityExp P) := by
    calc
      _ = ∑ k ∈ Finset.range (n+1), co n k :=
        tsum_eq_sum (fun k hk => by
          have hnk : n < k := by simp only [Finset.mem_range] at hk; omega
          simp only [co, vacuumPlanarSpatial_activityCoeff_pow_eq_zero P h0 n k hnk, smul_zero])
      _ = _ := by simp only [vacuumPlanarSpatial_activityExp, PowerSeries.coeff_mk, co]
  rw [← hn]
  exact norm_tsum_le_tsum_norm (hAbs.1 n)

/-- The centred connected activity coefficients can be evaluated at one
using their own absolute mass. The missing scalar factor is supplied
by the original moment series, whose coefficients are bounded
separately. -/
theorem vacuumPlanarSpatial_activityExp_centered_eval_of_summable
    {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (π : B →ₐ[ℂ] B) (hπ : ∀ a b, Commute (π a) b) (hcont : Continuous π)
    (f : PowerSeries B) (hf : PowerSeries.coeff 0 f = 1)
    (hF : Summable (fun n => ‖PowerSeries.coeff n f‖)) :
    let L := firstSourceOrdinaryLogSeries f
    let P := L - PowerSeries.map π.toRingHom L
    Summable (fun n => ‖PowerSeries.coeff n P‖) →
    π (∑' n, PowerSeries.coeff n f) * NormedSpace.exp (∑' n, PowerSeries.coeff n P) =
      ∑' n, PowerSeries.coeff n f := by
  intro L P hP
  let πL : B →L[ℂ] B := ⟨π.toLinearMap, hcont⟩
  let F := PowerSeries.map π.toRingHom f
  have hZero : PowerSeries.coeff 0 L = 0 := firstSourceOrdinaryLogSeries_zero f
  have hP₀ : PowerSeries.coeff 0 P = 0 := by
    simp only [P, map_sub, PowerSeries.coeff_map, hZero, map_zero, sub_zero]
  have hMap : Summable (fun n => ‖PowerSeries.coeff n F‖) := by
    apply (hF.mul_left ‖πL‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [show F = _ from rfl, PowerSeries.coeff_map]
    exact πL.le_opNorm _
  have hFmap : HasSum (fun n => PowerSeries.coeff n F) (π (∑' n, PowerSeries.coeff n f)) :=
    (hF.of_norm.hasSum.map πL πL.continuous).congr_fun (fun n => PowerSeries.coeff_map _ _ _)
  have hExp := vacuumPlanarSpatial_activityExp_hasSum_of_summable P hP₀ hP
  have hAbs := vacuumPlanarSpatial_activityExp_norm_summable P hP₀ hP
  rw [← hFmap.tsum_eq, ← hExp.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hMap hAbs]
  have hFactor : F * vacuumPlanarSpatial_activityExp P = f :=
    vacuumPlanarSpatial_activityExp_centered_factor π hπ f hf
  apply tsum_congr
  intro n
  rw [← PowerSeries.coeff_mul, hFactor]

/-- The centred log of a normalized Gaussian moment series
exponentiates to its actual moment at activity one after restoring
the scalar moment factor. Entire exponential moments pay this factor
without summing the scalar connected logarithm. -/
theorem vacuumPlanarSpatial_functional_centered_eval_of_summable
    {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (E : A →L[ℂ] B) (hE : E 1 = 1) (X : A)
    (π : B →ₐ[ℂ] B) (hπ : ∀ a b, Commute (π a) b) (hcont : Continuous π) :
    let f := firstSourceExternalMomentSeries E.toLinearMap X
    let L := firstSourceOrdinaryLogSeries f
    let P := L - PowerSeries.map π.toRingHom L
    Summable (fun n => ‖PowerSeries.coeff n P‖) →
    π (E (NormedSpace.exp X)) * NormedSpace.exp (∑' n, PowerSeries.coeff n P) =
      E (NormedSpace.exp X) := by
  intro f L P hP
  let term (n : ℕ) := ((n.factorial : ℂ)⁻¹) • E (X^n)
  have hterm (n : ℕ) : PowerSeries.coeff n f = term n := by
    simp only [f, term, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
      ContinuousLinearMap.coe_coe]
  have hMoment : HasSum term (E (NormedSpace.exp X)) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).map E E.continuous
    simpa only [Function.comp_def, map_smul] using h
  have hNorm : Summable (fun n => ‖PowerSeries.coeff n f‖) := by
    apply ((NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X).mul_left ‖E‖).of_nonneg_of_le
      (fun n => norm_nonneg _)
    intro n
    rw [hterm n, show term n = E (((n.factorial : ℂ)⁻¹) • X^n) from (map_smul E _ _).symm]
    exact E.le_opNorm _
  have hf : PowerSeries.coeff 0 f = 1 := by
    rw [hterm 0]
    simp only [term, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, hE]
  have hEq : (∑' n, PowerSeries.coeff n f) = E (NormedSpace.exp X) :=
    (tsum_congr hterm).trans hMoment.tsum_eq
  have h := vacuumPlanarSpatial_activityExp_centered_eval_of_summable π hπ hcont f hf hNorm hP
  change π (∑' n, PowerSeries.coeff n f) * NormedSpace.exp (∑' n, PowerSeries.coeff n P) =
    ∑' n, PowerSeries.coeff n f at h
  rwa [hEq] at h

end TiltedIsing.Impl.RG.Packet3

