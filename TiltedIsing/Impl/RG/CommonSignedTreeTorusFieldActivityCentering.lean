-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldActivityMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityCentered
import Mathlib.Tactic

/-! # Finite normalization of the formal torus activity series -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PowerSeries

private theorem physicalActivityExp_zero {B : Type*} [Ring B] [Algebra ℂ B] :
    vacuumPlanarSpatial_activityExp (0 : PowerSeries B) = 1 := by
  ext n
  rw [vacuumPlanarSpatial_activityExp, PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

private theorem physicalActivityExp_constantCoeff {B : Type*} [Ring B] [Algebra ℂ B]
    (P : PowerSeries B) : PowerSeries.coeff 0 (vacuumPlanarSpatial_activityExp P) = 1 := by
  simp [vacuumPlanarSpatial_activityExp]

private theorem physicalActivityExp_inj {B : Type*} [Ring B] [Algebra ℂ B]
    (f g : PowerSeries B) (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0)
    (h : vacuumPlanarSpatial_activityExp f = vacuumPlanarSpatial_activityExp g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact hf.trans hg.symm
    have hall (r : ℕ) (hr : r ≠ 1) :
        PowerSeries.coeff n (f^r) = PowerSeries.coeff n (g^r) := by
      cases r with
      | zero => simp
      | succ r =>
        have hr' : 0 < r := Nat.pos_of_ne_zero (by intro e; exact hr (by simp [e]))
        rw [pow_succ', pow_succ', PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro a ha
        have ha := Finset.mem_antidiagonal.mp ha
        by_cases h₁ : a.1 = 0
        · simp [h₁,hf,hg]
        by_cases h₂ : a.2 = 0
        · rw [h₂, vacuumPlanarSpatial_activityCoeff_pow_eq_zero f hf 0 r hr',
            vacuumPlanarSpatial_activityCoeff_pow_eq_zero g hg 0 r hr', mul_zero, mul_zero]
        rw [ih a.1 (by omega)]
        rw [firstSource_power_coeff_congr f g a.2 (fun k hk => ih k (by omega)) r a.2 le_rfl]
    have he := congrArg (PowerSeries.coeff n) h
    simp only [vacuumPlanarSpatial_activityExp, PowerSeries.coeff_mk, ← Finset.sum_sub_distrib] at he
    have hzero : (∑ r ∈ Finset.range (n+1), ((r.factorial : ℂ)⁻¹) •
        (PowerSeries.coeff n (f^r) - PowerSeries.coeff n (g^r))) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr he
    rw [Finset.sum_eq_single 1] at hzero
    · exact sub_eq_zero.mp (by simpa using hzero)
    · intro r _ hr
      rw [hall r hr, sub_self, smul_zero]
    · intro hr
      exact False.elim (hr (Finset.mem_range.mpr (by omega)))

/-- The centred connected series is the formal logarithm of the
moment normalized by its scalar series. The scalar normalization is
computed by a separately absolutely summable formal exponential. -/
theorem physicalActivity_centeredLog_eq_normalized
    {B : Type*} [Ring B] [Algebra ℂ B] (π : B →ₐ[ℂ] B)
    (hπ : ∀ a b, Commute (π a) b) (f : PowerSeries B)
    (hf : PowerSeries.coeff 0 f = 1) :
    let L := firstSourceOrdinaryLogSeries f
    let M := PowerSeries.map π.toRingHom L
    let N := vacuumPlanarSpatial_activityExp (-M) * f
    PowerSeries.coeff 0 N = 1 ∧ firstSourceOrdinaryLogSeries N = L-M := by
  intro L M N
  have hL : PowerSeries.coeff 0 L = 0 := firstSourceOrdinaryLogSeries_zero f
  have hM : PowerSeries.coeff 0 M = 0 := by rw [show M = _ from rfl, PowerSeries.coeff_map, hL, map_zero]
  have hNeg : PowerSeries.coeff 0 (-M) = 0 := by rw [map_neg, hM, neg_zero]
  have hN : PowerSeries.coeff 0 N = 1 := by
    rw [show N = _ from rfl, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff, physicalActivityExp_constantCoeff, hf, one_mul]
  refine ⟨hN, physicalActivityExp_inj _ _ (firstSourceOrdinaryLogSeries_zero N)
    (by rw [map_sub, hL, hM, sub_zero]) ?_⟩
  rw [vacuumPlanarSpatial_activityExp_logSeries N hN]
  have hVac : PowerSeries.map π.toRingHom f = vacuumPlanarSpatial_activityExp M :=
    (congrArg (PowerSeries.map π.toRingHom) (vacuumPlanarSpatial_activityExp_logSeries f hf).symm).trans
      (vacuumPlanarSpatial_activityExp_map π L).symm
  have hInverse : vacuumPlanarSpatial_activityExp (-M) * vacuumPlanarSpatial_activityExp M = 1 := by
    rw [← vacuumPlanarSpatial_activityExp_add _ _ hNeg hM (Commute.refl M).neg_left,
      neg_add_cancel, physicalActivityExp_zero]
  have hFactor : PowerSeries.map π.toRingHom f * vacuumPlanarSpatial_activityExp (L-M) = f :=
    vacuumPlanarSpatial_activityExp_centered_factor π hπ f hf
  change vacuumPlanarSpatial_activityExp (-M) * f = _
  rw [← hFactor, hVac, ← mul_assoc, hInverse, one_mul]

end TiltedIsing.Impl.RG.Packet3

