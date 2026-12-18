-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityCentered
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityCentered
import Mathlib.Tactic

/-! # Field activity mass from the scalar logarithm and the nilpotent exterior ideal -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PowerSeries

private theorem activityExp_zero {B : Type*} [Ring B] [Algebra ℂ B] :
    vacuumPlanarSpatial_activityExp (0 : PowerSeries B) = 1 := by
  ext n
  rw [vacuumPlanarSpatial_activityExp,coeff_mk, ← Finset.sum_erase_add _ _
    (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
  have hz : (∑ r ∈ (Finset.range (n+1)).erase 0,
      ((r.factorial : ℂ)⁻¹) • coeff n ((0 : PowerSeries B)^r)) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    rw [zero_pow (Finset.mem_erase.mp hr).1, map_zero, smul_zero]
  simp [hz]

private theorem activityExp_injective_of_coeff_zero
    {B : Type*} [Ring B] [Algebra ℂ B] {f g : PowerSeries B}
    (hf : coeff 0 f = 0) (hg : coeff 0 g = 0)
    (he : vacuumPlanarSpatial_activityExp f = vacuumPlanarSpatial_activityExp g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hf.trans hg.symm
    | succ n =>
      have hcoeff := congrArg (coeff (n+1)) he
      simp only [vacuumPlanarSpatial_activityExp, coeff_mk] at hcoeff
      rw [← Finset.sum_erase_add _ _ (show 1 ∈ Finset.range (n+2) from
        Finset.mem_range.mpr (by omega)), ← Finset.sum_erase_add _ _ (show 1 ∈
          Finset.range (n+2) from Finset.mem_range.mpr (by omega))] at hcoeff
      have hRest :
          (∑ r ∈ (Finset.range (n+2)).erase 1, ((r.factorial : ℂ)⁻¹) • coeff (n+1) (f^r)) =
            ∑ r ∈ (Finset.range (n+2)).erase 1, ((r.factorial : ℂ)⁻¹) • coeff (n+1) (g^r) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr₁ := (Finset.mem_erase.mp hr).1
        congr 1
        cases r with
        | zero => simp
        | succ r =>
          have hr₀ : 0 < r := by omega
          rw [pow_succ', pow_succ', coeff_mul, coeff_mul]
          apply Finset.sum_congr rfl
          intro p hp
          have hsum := Finset.mem_antidiagonal.mp hp
          by_cases h₁ : p.1 = 0
          · rw [h₁,hf,hg,zero_mul,zero_mul]
          by_cases h₂ : p.2 = 0
          · rw [h₂, vacuumPlanarSpatial_activityCoeff_pow_eq_zero f hf 0 r hr₀,
              vacuumPlanarSpatial_activityCoeff_pow_eq_zero g hg 0 r hr₀, mul_zero, mul_zero]
          rw [ih p.1 (by omega), firstSource_power_coeff_congr f g n
            (fun j hj => ih j (by omega)) r p.2 (by omega)]
      rw [hRest] at hcoeff
      simpa only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one,
        add_right_inj] using hcoeff

/-- If the scalar logarithm has absolute coefficient mass, the positive
logarithm on a nilpotent augmentation ideal has absolute coefficient mass
as well. The normalized moment is a product with the exponential of the
negative scalar logarithm. Its positive logarithm is a finite polynomial. -/
theorem vacuumPlanarSpatial_centeredLog_norm_summable_of_scalarActivity
    {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (π : B →ₐ[ℂ] B) (hπ : ∀ a b, Commute (π a) b) (hidem : ∀ a, π (π a) = π a)
    (hNil : ∀ q : PowerSeries B, PowerSeries.map π.toRingHom q = 0 → IsNilpotent q)
    (f : PowerSeries B) (hf : coeff 0 f = 1)
    (hF : Summable (fun n => ‖coeff n f‖)) :
    let L := firstSourceOrdinaryLogSeries f
    let M := PowerSeries.map π.toRingHom L
    Summable (fun n => ‖coeff n M‖) → Summable (fun n => ‖coeff n (L-M)‖) := by
  intro L M hM
  let P := L-M
  let exp := vacuumPlanarSpatial_activityExp (B := B)
  let Q := exp P
  have hL₀ : coeff 0 L = 0 := firstSourceOrdinaryLogSeries_zero f
  have hM₀ : coeff 0 M = 0 := by rw [show M = _ from rfl, coeff_map, hL₀, map_zero]
  have hP₀ : coeff 0 P = 0 := by rw [show P = L-M from rfl,map_sub,hL₀,hM₀,sub_zero]
  have hneg₀ : coeff 0 (-M) = 0 := by rw [map_neg,hM₀,neg_zero]
  have hQ : exp M * Q = f := by
    have hMap : PowerSeries.map π.toRingHom f = exp M :=
      (congrArg (PowerSeries.map π.toRingHom) (vacuumPlanarSpatial_activityExp_logSeries f hf).symm).trans
        (vacuumPlanarSpatial_activityExp_map π L).symm
    rw [← hMap]
    exact vacuumPlanarSpatial_activityExp_centered_factor π hπ f hf
  have hInv : exp (-M) * exp M = 1 := by
    change vacuumPlanarSpatial_activityExp (-M) * vacuumPlanarSpatial_activityExp M = 1
    rw [← vacuumPlanarSpatial_activityExp_add (-M) M hneg₀ hM₀ (Commute.refl M).neg_left,
      neg_add_cancel,activityExp_zero]
  have hQEq : Q = exp (-M) * f := by rw [← hQ, ← mul_assoc,hInv,one_mul]
  have hE : Summable (fun n => ‖coeff n (exp (-M))‖) :=
    vacuumPlanarSpatial_activityExp_norm_summable (-M) hneg₀ (by simpa only [map_neg,norm_neg])
  have hQAbs : Summable (fun n => ‖coeff n Q‖) := by
    rw [hQEq]
    simpa only [coeff_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hE hF
  have hQ₀ : coeff 0 Q = 1 := by simp [Q,exp,vacuumPlanarSpatial_activityExp]
  have hMapP : PowerSeries.map π.toRingHom P = 0 := by
    ext n
    simp only [P,map_sub,coeff_map, M,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,hidem,
      sub_self, map_zero]
  have hMapQ : PowerSeries.map π.toRingHom (Q-1) = 0 := by
    rw [map_sub,map_one,show Q = vacuumPlanarSpatial_activityExp P from rfl,
      ← vacuumPlanarSpatial_activityExp_map,hMapP]
    rw [activityExp_zero,sub_self]
  obtain ⟨N,hN⟩ := hNil _ hMapQ
  have hPQ : P = firstSourceOrdinaryLogSeries Q := by
    apply activityExp_injective_of_coeff_zero hP₀ (firstSourceOrdinaryLogSeries_zero Q)
    exact (vacuumPlanarSpatial_activityExp_logSeries Q hQ₀).symm
  have hFinit (n : ℕ) : coeff n P =
      ∑ r ∈ (Finset.range (N+1)).erase 0, (((-1 : ℂ)^(r-1))/(r : ℂ)) • coeff n ((Q-1)^r) := by
    rw [hPQ,firstSourceOrdinaryLogSeries,coeff_mk,firstSourceOrdinaryLogCoefficient]
    by_cases h : n ≤ N
    · apply Finset.sum_subset
        (Finset.erase_subset_erase 0 (Finset.range_mono (Nat.succ_le_succ h)))
      intro r hrBig hrSmall
      have hnr : n < r := by
        by_contra! hle
        exact hrSmall (Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hrBig).1, Finset.mem_range.mpr (Nat.lt_succ_of_le hle)⟩)
      rw [firstSource_normalized_high_power Q hQ₀ n r hnr, smul_zero]
    · symm
      apply Finset.sum_subset
        (Finset.erase_subset_erase 0 (Finset.range_mono (Nat.succ_le_succ (le_of_not_ge h))))
      intro r hrBig hrSmall
      have hnr : N ≤ r := by
        by_contra! hlt
        exact hrSmall (Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hrBig).1, Finset.mem_range.mpr (Nat.lt_succ_of_le hlt.le)⟩)
      rw [pow_eq_zero_of_le hnr hN, map_zero, smul_zero]
  have hAbs : Summable (fun n => ‖coeff n (Q-1)‖) := by
    have hOne : Summable (fun n => ‖coeff n (1 : PowerSeries B)‖) := by
      simpa only [pow_zero] using (firstSourceBanachSeries_pow Q hQAbs 0).1
    refine (hQAbs.add hOne).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    rw [map_sub]
    exact norm_sub_le _ _
  simp_rw [show L-M = P from rfl,hFinit]
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
  apply summable_sum
  intro r _
  simpa only [norm_smul] using ((firstSourceBanachSeries_pow (Q-1) hAbs r).1.mul_left
    ‖(((-1 : ℂ)^(r-1))/(r : ℂ))‖)

end TiltedIsing.Impl.RG.Packet3

