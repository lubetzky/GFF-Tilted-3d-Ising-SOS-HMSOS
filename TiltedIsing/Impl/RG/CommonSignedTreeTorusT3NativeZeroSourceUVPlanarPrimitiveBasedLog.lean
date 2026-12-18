-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveSummation
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import TiltedIsing.Impl.RG.FirstSourcesOrdinaryExponential
import Mathlib.Tactic

/-! # Evaluation of the primitive logarithm after correction-activity normalization -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PowerSeries

/-- View the primitive-degree zero slice of the correction moment in
the original bivariate ring, by embedding the correction series with
constant primitive coefficients. -/
@[expose] noncomputable def physicalT3NativeUVPlanarLiftCorrection
    {B : Type*} [Ring B] (F : PowerSeries B) : PowerSeries (PowerSeries B) :=
  PowerSeries.map (PowerSeries.C : B →+* PowerSeries B) F

private noncomputable def nativeUVPlanarPrimitiveSwap (B : Type*) [Ring B] :
    PowerSeries (PowerSeries B) →+* PowerSeries (PowerSeries B) where
  toFun F := PowerSeries.mk (fun k => PowerSeries.mk (fun n => coeff k (coeff n F)))
  map_zero' := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    simp only [coeff_mk, map_zero]
  map_one' := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    by_cases hk : k = 0 <;> by_cases hn : n = 0 <;> simp [coeff_one, hk, hn]
  map_add' F G := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    simp only [coeff_mk, map_add]
  map_mul' F G := by
    apply PowerSeries.ext
    intro k
    apply PowerSeries.ext
    intro n
    simp only [coeff_mk, coeff_mul, map_sum]
    exact Finset.sum_comm

/-- In the fixed-primitive-degree logarithm sum, the coefficient at
correction order `n` is the primitive coefficient of the original
signed order-`n` logarithm. This exchanges the two finite coefficient
operations before taking any infinite sum. The moment is normalized
at primitive degree zero and correction order zero. -/
theorem physicalT3_nativeUVPlanarPrimitiveLog_coeff_comm
    {B : Type*} [Ring B] [Algebra ℂ B]
    (F : PowerSeries (PowerSeries B))
    (hCorrection : coeff 0 F = 1)
    (hPrimitive : PowerSeries.map (constantCoeff : PowerSeries B →+* B) F = 1)
    (n k : ℕ) :
    coeff k (firstSourceOrdinaryLogCoefficient F n) =
      ∑ r ∈ (Finset.range (k+1)).erase 0,
        (((-1 : ℂ)^(r-1))/(r : ℂ)) • coeff k (coeff n ((F-1)^r)) := by
  let S := nativeUVPlanarPrimitiveSwap B
  let row (r : ℕ) := (((-1 : ℂ)^(r-1))/(r : ℂ)) • coeff k (coeff n ((F-1)^r))
  have hS : coeff 0 (S F) = 1 := by
    apply PowerSeries.ext
    intro j
    simpa only [S, nativeUVPlanarPrimitiveSwap, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, coeff_mk, coeff_map, ← coeff_zero_eq_constantCoeff] using
      congrArg (coeff j) hPrimitive
  have hCoeff (r : ℕ) : coeff n (coeff k ((S F-1)^r)) = coeff k (coeff n ((F-1)^r)) := by
    have h : (S F-1)^r = S ((F-1)^r) := by simp only [map_pow, map_sub, map_one]
    rw [h]
    simp only [S, nativeUVPlanarPrimitiveSwap, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, coeff_mk]
  have hHighCorrection (r : ℕ) (hr : n < r) : row r = 0 := by
    dsimp only [row]
    rw [firstSource_normalized_high_power F hCorrection n r hr, map_zero, smul_zero]
  have hHighPrimitive (r : ℕ) (hr : k < r) : row r = 0 := by
    dsimp only [row]
    rw [← hCoeff, firstSource_normalized_high_power (S F) hS k r hr, map_zero, smul_zero]
  simp only [firstSourceOrdinaryLogCoefficient, map_sum, coeff_smul]
  change (∑ r ∈ (Finset.range (n+1)).erase 0, row r) = ∑ r ∈ (Finset.range (k+1)).erase 0, row r
  rcases le_total n k with h | h
  · apply Finset.sum_subset (Finset.erase_subset_erase 0 (Finset.range_mono (by omega)))
    intro r hr hn
    apply hHighCorrection
    have hne := (Finset.mem_erase.mp hr).1
    by_contra! hle
    exact hn (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩)
  · symm
    apply Finset.sum_subset (Finset.erase_subset_erase 0 (Finset.range_mono (by omega)))
    intro r hr hk
    apply hHighPrimitive
    have hne := (Finset.mem_erase.mp hr).1
    by_contra! hle
    exact hk (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩)

/-- At each retained primitive order the finite logarithm polynomial
can be evaluated after summing the correction activity. Each power
uses the signed Cauchy product, and absolute summability is needed
only at the individual primitive orders. -/
theorem physicalT3_nativeUVPlanarPrimitiveLog_hasSum_of_summable
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (F : PowerSeries (PowerSeries B))
    (hF : ∀ k, Summable (fun n => ‖coeff k (coeff n F)‖))
    (k : ℕ) :
    HasSum (fun n : ℕ => ∑ r ∈ (Finset.range (k+1)).erase 0,
        (((-1 : ℂ)^(r-1))/(r : ℂ)) • coeff k (coeff n ((F-1)^r)))
      (firstSourceOrdinaryLogCoefficient (physicalT3NativeUVPlanarSumCorrectionActivity F) k) := by
  obtain ⟨hOne, hSumOne⟩ :=
    physicalT3_nativeUVPlanarSumCorrectionActivity_pow F hF 0
  simp only [pow_zero] at hOne hSumOne
  have hSub : ∀ j, Summable (fun n => ‖coeff j (coeff n (F-1))‖) := by
    intro j
    refine ((hF j).add (hOne j)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    simp only [map_sub]
    exact norm_sub_le _ _
  have hSumSub :
      physicalT3NativeUVPlanarSumCorrectionActivity (F-1) =
        physicalT3NativeUVPlanarSumCorrectionActivity F - 1 := by
    rw [← hSumOne]
    ext j
    simp only [physicalT3NativeUVPlanarSumCorrectionActivity, coeff_mk, map_sub]
    exact (hF j).of_norm.tsum_sub (hOne j).of_norm
  unfold firstSourceOrdinaryLogCoefficient
  apply hasSum_sum
  intro r _
  obtain ⟨hPow, hSumPow⟩ :=
    physicalT3_nativeUVPlanarSumCorrectionActivity_pow (F-1) hSub r
  have h := (hPow k).of_norm.hasSum
  have hEval := congrArg (coeff k) (hSumPow.trans (congrArg (· ^ r) hSumSub))
  simp only [physicalT3NativeUVPlanarSumCorrectionActivity, coeff_mk] at hEval
  rw [hEval] at h
  exact h.const_smul _

/-- Normalize by the entire primitive-degree zero correction moment
before taking its primitive logarithm. An absolutely summable inverse
of that slice, when evaluated at correction activity one, gives the
left inverse of the full evaluated zero-activity factor. -/
theorem physicalT3_nativeUVPlanarNormalizedPrimitiveLog_hasSum_of_inverse
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (F : PowerSeries (PowerSeries B)) (V : PowerSeries B)
    (hF : ∀ k, Summable (fun n => ‖coeff k (coeff n F)‖))
    (hV : Summable (fun n => ‖coeff n V‖))
    (hF₀ : coeff 0 F = 1) (hV₀ : coeff 0 V = 1)
    (hInverse : V * PowerSeries.map (constantCoeff : PowerSeries B →+* B) F = 1)
    (k : ℕ) :
    let L := physicalT3NativeUVPlanarLiftCorrection V
    let u := ∑' n, coeff n V
    let M := physicalT3NativeUVPlanarSumCorrectionActivity F
    u * coeff 0 M = 1 ∧
    HasSum (fun n : ℕ => coeff k (firstSourceOrdinaryLogCoefficient (L*F) n))
      (firstSourceOrdinaryLogCoefficient (C u * M) k) := by
  intro L u M
  have hL : ∀ j, Summable (fun n => ‖coeff j (coeff n L)‖) := by
    intro j
    by_cases hj : j = 0
    · subst j
      simpa only [L, physicalT3NativeUVPlanarLiftCorrection, coeff_map, coeff_C, ite_true] using hV
    · simp [L, physicalT3NativeUVPlanarLiftCorrection, coeff_C, hj]
  have hSumL : physicalT3NativeUVPlanarSumCorrectionActivity L = C u := by
    ext j
    by_cases hj : j = 0
    · subst j
      simp [L, u, physicalT3NativeUVPlanarLiftCorrection,
        physicalT3NativeUVPlanarSumCorrectionActivity, coeff_C]
    · simp [L, physicalT3NativeUVPlanarLiftCorrection,
        physicalT3NativeUVPlanarSumCorrectionActivity, coeff_C, hj]
  obtain ⟨hLF, hSumLF⟩ := physicalT3_nativeUVPlanarSumCorrectionActivity_mul L F hL hF
  have hEval : physicalT3NativeUVPlanarSumCorrectionActivity (L*F) = C u * M := by
    rw [hSumLF, hSumL]
  have hNorm : PowerSeries.map (constantCoeff : PowerSeries B →+* B) (L*F) = 1 := by
    have hMapL : PowerSeries.map (constantCoeff : PowerSeries B →+* B) L = V := by
      ext n
      simp only [L, physicalT3NativeUVPlanarLiftCorrection, coeff_map, constantCoeff_C]
    rw [map_mul, hMapL, hInverse]
  have hZero n : coeff 0 (coeff n (L*F)) = coeff n (1 : PowerSeries B) := by
    simpa only [coeff_map, ← coeff_zero_eq_constantCoeff] using congrArg (coeff n) hNorm
  have hEvalZero : coeff 0 (physicalT3NativeUVPlanarSumCorrectionActivity (L*F)) = 1 := by
    simp only [physicalT3NativeUVPlanarSumCorrectionActivity, coeff_mk, hZero]
    rw [tsum_eq_single 0]
    · exact coeff_zero_one
    · intro n hn
      simp only [coeff_one, ite_eq_right hn]
  rw [hEval, coeff_C_mul] at hEvalZero
  refine ⟨hEvalZero, ?_⟩
  rw [← hEval]
  have hL₀ : coeff 0 L = 1 := by
    simp only [L, physicalT3NativeUVPlanarLiftCorrection, coeff_map, hV₀, map_one]
  have hLF₀ : coeff 0 (L*F) = 1 := by
    calc
      coeff 0 (L*F) = coeff 0 L * coeff 0 F := by simp only [coeff_zero_eq_constantCoeff, map_mul]
      _ = 1 := by rw [hL₀, hF₀, mul_one]
  exact (physicalT3_nativeUVPlanarPrimitiveLog_hasSum_of_summable (L*F) hLF k).congr_fun
    (fun n => physicalT3_nativeUVPlanarPrimitiveLog_coeff_comm (L*F) hLF₀ hNorm n k)

end TiltedIsing.Impl.RG.Packet3
