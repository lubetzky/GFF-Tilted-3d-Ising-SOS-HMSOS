-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Summing a correction activity with the primitive degree held fixed -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Sum the auxiliary correction-order series at one, retaining every
coefficient of the primitive activity. The summation results below use
absolute summability separately at each primitive degree. -/
@[expose] noncomputable def physicalT3NativeUVPlanarSumCorrectionActivity
    {A : Type*} [NormedRing A] (F : PowerSeries (PowerSeries A)) : PowerSeries A :=
  PowerSeries.mk fun k => ∑' n, PowerSeries.coeff k (PowerSeries.coeff n F)

/-- Summing the auxiliary correction orders preserves the signed
ordered Cauchy product at every primitive degree. Both the coefficient
sum for the product and the corresponding identity are supplied. -/
theorem physicalT3_nativeUVPlanarSumCorrectionActivity_mul
    {A : Type*} [NormedRing A] [CompleteSpace A]
    (F G : PowerSeries (PowerSeries A))
    (hF : ∀ k, Summable (fun n => ‖PowerSeries.coeff k (PowerSeries.coeff n F)‖))
    (hG : ∀ k, Summable (fun n => ‖PowerSeries.coeff k (PowerSeries.coeff n G)‖)) :
    (∀ k, Summable (fun n => ‖PowerSeries.coeff k (PowerSeries.coeff n (F * G))‖)) ∧
      physicalT3NativeUVPlanarSumCorrectionActivity (F * G) =
        physicalT3NativeUVPlanarSumCorrectionActivity F *
          physicalT3NativeUVPlanarSumCorrectionActivity G := by
  let u (k n : ℕ) := PowerSeries.coeff k (PowerSeries.coeff n F)
  let v (k n : ℕ) := PowerSeries.coeff k (PowerSeries.coeff n G)
  let row (ij : ℕ × ℕ) (n : ℕ) :=
    ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, u ij.1 ab.1 * v ij.2 ab.2
  have hCoeff (k n : ℕ) : PowerSeries.coeff k (PowerSeries.coeff n (F * G)) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, row ij n := by
    simp only [PowerSeries.coeff_mul, map_sum, u, v, row]
    exact Finset.sum_comm
  have hRow (ij : ℕ × ℕ) : Summable (fun n => ‖row ij n‖) :=
    summable_norm_sum_mul_antidiagonal_of_summable_norm (hF ij.1) (hG ij.2)
  constructor
  · intro k
    simp only [hCoeff]
    exact (summable_sum (s := Finset.HasAntidiagonal.antidiagonal k) (fun ij _ => hRow ij)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
  · ext k
    simp only [physicalT3NativeUVPlanarSumCorrectionActivity, PowerSeries.coeff_mk, hCoeff]
    rw [PowerSeries.coeff_mul, Summable.tsum_finsetSum (fun ij _ => (hRow ij).of_norm)]
    simp only [PowerSeries.coeff_mk]
    apply Finset.sum_congr rfl
    intro ij _
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (hF ij.1) (hG ij.2)).symm

/-- Each ordered power of a summed correction activity can be formed
before or after the auxiliary summation. This applies to the finite
powers in the exterior logarithm and exponential. -/
theorem physicalT3_nativeUVPlanarSumCorrectionActivity_pow
    {A : Type*} [NormedRing A] [CompleteSpace A]
    (F : PowerSeries (PowerSeries A))
    (hF : ∀ k, Summable (fun n => ‖PowerSeries.coeff k (PowerSeries.coeff n F)‖))
    (r : ℕ) :
    (∀ k, Summable (fun n => ‖PowerSeries.coeff k (PowerSeries.coeff n (F^r))‖)) ∧
      physicalT3NativeUVPlanarSumCorrectionActivity (F^r) =
        (physicalT3NativeUVPlanarSumCorrectionActivity F)^r := by
  induction r with
  | zero =>
    simp only [pow_zero]
    refine ⟨fun k => summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_), ?_⟩
    · simp only [Finset.mem_singleton] at hn
      simp [PowerSeries.coeff_one, hn]
    · ext k
      simp only [physicalT3NativeUVPlanarSumCorrectionActivity, PowerSeries.coeff_mk]
      rw [tsum_eq_single 0]
      · rw [PowerSeries.coeff_zero_one]
      · intro n hn
        simp [PowerSeries.coeff_one, hn]
  | succ r ih =>
    rw [pow_succ, pow_succ]
    obtain ⟨hAbs, hProduct⟩ :=
      physicalT3_nativeUVPlanarSumCorrectionActivity_mul (F^r) F ih.1 hF
    exact ⟨hAbs, hProduct.trans (congrArg (· * physicalT3NativeUVPlanarSumCorrectionActivity F) ih.2)⟩

end TiltedIsing.Impl.RG.Packet3
