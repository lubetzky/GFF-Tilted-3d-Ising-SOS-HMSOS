-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveBasedLog
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldScalarActivity
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments

/-! # Remove the primitive-zero normalization from positive primitive orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PowerSeries

private theorem nativeUVPlanar_commute_logCoeff
    {B : Type*} [Ring B] [Algebra ℂ B] (a : B) (A : PowerSeries B)
    (hA : ∀ i, Commute a (coeff i A)) (n : ℕ) :
    Commute a (firstSourceOrdinaryLogCoefficient A n) := by
  have hOne (i : ℕ) : Commute a (coeff i (1 : PowerSeries B)) := by
    rw [coeff_one]
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  have hBase (i : ℕ) : Commute a (coeff i (A-1)) := by
    rw [map_sub]
    exact (hA i).sub_right (hOne i)
  have hPow (r : ℕ) : ∀ i, Commute a (coeff i ((A-1)^r)) := by
    induction r with
    | zero => simpa only [pow_zero] using hOne
    | succ r ih =>
      intro i
      rw [pow_succ, coeff_mul]
      exact Commute.sum_right _ _ _ fun p _ => (ih p.1).mul_right (hBase p.2)
  unfold firstSourceOrdinaryLogCoefficient
  exact Commute.sum_right _ _ _ fun r _ => (hPow r n).smul_right _

private theorem nativeUVPlanar_logSeries_mul_of_commutingCoeffs
    {B : Type*} [Ring B] [Algebra ℂ B] (A F : PowerSeries B)
    (hA : coeff 0 A = 1) (hF : coeff 0 F = 1)
    (hComm : ∀ i j, Commute (coeff i A) (coeff j F)) :
    firstSourceOrdinaryLogSeries (A*F) =
      firstSourceOrdinaryLogSeries A + firstSourceOrdinaryLogSeries F := by
  let L := firstSourceOrdinaryLogSeries A
  let M := firstSourceOrdinaryLogSeries F
  have hL : coeff 0 L = 0 := firstSourceOrdinaryLogSeries_zero A
  have hM : coeff 0 M = 0 := firstSourceOrdinaryLogSeries_zero F
  have hAF : coeff 0 (A*F) = 1 := by
    simp only [coeff_zero_eq_constantCoeff, map_mul] at hA hF ⊢
    rw [hA, hF, mul_one]
  have hLM : Commute L M := by
    show L*M = M*L
    ext n
    rw [coeff_mul, coeff_mul]
    calc
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.2 M * coeff p.1 L := by
        apply Finset.sum_congr rfl
        intro p _
        simp only [L, M, firstSourceOrdinaryLogSeries, coeff_mk]
        apply Commute.eq
        apply nativeUVPlanar_commute_logCoeff _ F
        intro j
        exact (nativeUVPlanar_commute_logCoeff (coeff j F) A
          (fun i => (hComm i j).symm) p.1).symm
      _ = _ := Finset.Nat.sum_antidiagonal_swap (n := n)
        (f := fun p => coeff p.1 M * coeff p.2 L)
  have hSum : coeff 0 (L+M) = 0 := by rw [map_add, hL, hM, add_zero]
  apply activityExp_injective_of_coeff_zero (firstSourceOrdinaryLogSeries_zero _) hSum
  rw [vacuumPlanarSpatial_activityExp_logSeries _ hAF,
    vacuumPlanarSpatial_activityExp_add L M hL hM hLM,
    vacuumPlanarSpatial_activityExp_logSeries _ hA,
    vacuumPlanarSpatial_activityExp_logSeries _ hF]

/-- At positive primitive degree the normalized correction logarithm
has the same signed coefficient as the ordinary correction logarithm.
Coefficientwise commutation is sufficient, as for the even exterior
subalgebra. The normalization factor has primitive degree zero. -/
theorem physicalT3_nativeUVPlanarBasedLog_positiveCoeff_eq_of_commutingCoeffs
    {B : Type*} [Ring B] [Algebra ℂ B]
    (V : PowerSeries B) (F : PowerSeries (PowerSeries B))
    (hV : coeff 0 V = 1) (hF : coeff 0 F = 1)
    (hComm : ∀ i j k, Commute (coeff i V) (coeff k (coeff j F)))
    (r k : ℕ) (hk : k ≠ 0) :
    let L := physicalT3NativeUVPlanarLiftCorrection V
    coeff k (firstSourceOrdinaryLogCoefficient (L*F) r) =
      coeff k (firstSourceOrdinaryLogCoefficient F r) := by
  intro L
  have hL₀ : coeff 0 L = 1 := by
    simp only [L, physicalT3NativeUVPlanarLiftCorrection, coeff_map, hV, map_one]
  have hL (i j : ℕ) : Commute (coeff i L) (coeff j F) := by
    rw [show coeff i L = C (coeff i V) by
      simp only [L, physicalT3NativeUVPlanarLiftCorrection, coeff_map]]
    show C (coeff i V) * coeff j F = coeff j F * C (coeff i V)
    ext k
    rw [coeff_C_mul, coeff_mul_C]
    exact hComm i j k
  have h := congrArg (fun H => coeff k (coeff r H))
    (nativeUVPlanar_logSeries_mul_of_commutingCoeffs L F hL₀ hF hL)
  have hLogL :
      firstSourceOrdinaryLogCoefficient L r = C (firstSourceOrdinaryLogCoefficient V r) := by
    let c : B →ₐ[ℂ] PowerSeries B := ⟨C, fun _ => PowerSeries.algebraMap_apply.symm⟩
    exact (firstSourceOrdinaryLogCoefficient_map c V r).symm
  simpa only [map_add, firstSourceOrdinaryLogSeries, coeff_mk, hLogL, coeff_C,
    ite_eq_right hk, zero_add] using h

end TiltedIsing.Impl.RG.Packet3
