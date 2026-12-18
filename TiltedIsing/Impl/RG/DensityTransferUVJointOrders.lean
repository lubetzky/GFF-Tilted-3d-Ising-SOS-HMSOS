-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJointRawLog
import all TiltedIsing.Impl.Reference.NativeUVRawResummation
import all TiltedIsing.Impl.Reference.C3AnnularNativeMoments
import all TiltedIsing.Impl.Reference.C3WardUVAbsolute
import all TiltedIsing.Impl.Reference.C3AnnularLogResummation
import all TiltedIsing.Impl.Reference.C3AnnularNativeResummation
import Mathlib.Tactic

/-! # Resumming the signed joint UV orders at fixed cutoff -/

public section

open MvPowerSeries Metric

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock Packet7R1

attribute [local instance] markedFinite markedNormedRing markedComplete
attribute [local instance] resummationNormedAlgebra resummationAddGroup resummationContinuousSMul

/-- With a nonvanishing vacuum on the activity disc, the full joint UV
mode is read by the signed two-mark Wick orders, including the free order. -/
theorem nativeUVJointDensityMode_coord_hasSum_of_vacuum
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L) (N : ℤ)
    (w : Fin 2 → ℤˣ) (n : Fin 2 → ℤ × ℤ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (hVac : ∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian (x*g) L N) ≠ 0) :
    let a (i : Fin 2) (p : ℤ × ℤ) :=
      if p = n i then ((L : ℂ)^2)⁻¹ * ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
    HasSum (fun r => nativeUVRawOrder D g L N r w a u)
      ((basis _).coord u (nativeUVJointDensityMode D g L N (w 0) (w 1) (n 0) (n 1))) := by
  intro a
  let Z := nativeUVRawPartition D g L N w a
  let R := packet7C3UVMarkedReadout D L N
  let W := nativeUVRawWeight D g L N (w 0) (w 1) (a 0) (a 1)
  let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
    PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
  let d (i : Fin 2) (U : MvPowerSeries (Option (Fin 2))
      (Algebra.even (irDim (gmt20NativeUVRadius N) L))) := pderiv (some i) U
  let S := referenceUV_formalSourceLog Z
  let S₁₂ := read (d 0 (d 1 S))
  have hZ : Z.constantCoeff = 1 := nativeUVRawPartition_constant D g L N w a
  obtain ⟨hpoly, hEval⟩ := rawUVPartition_polynomial D g L N w a
  let K := 4*irDim (gmt20NativeUVRadius N) L+2
  obtain ⟨Q, hQ, hQnorm⟩ := wardPolynomial_powerSeries_inverse_of_isUnit (read Z) K
    (fun r hr => (hpoly r hr).1) (3/2) (by norm_num) (fun x hx => by
      have he := hEval x
      exact Eq.mpr (congrArg (fun A : Alg (irDim (packet7InitialRadius D) L) => IsUnit A) he)
        (wardVacuumWeight_isUnit _ (hVac x (by simpa using hx))))
  change Q * read Z = 1 at hQ
  have hsingle (i : Fin 2) : Summable (fun r => ‖PowerSeries.coeff r (read (d i S))‖) :=
    nativeUVRawPartition_summable_of_vacuum D g L N w a hVac i
  have hproduct : read (d 0 (d 1 Z)) = read Z * (S₁₂ + read (d 0 S) * read (d 1 S)) := by
    simpa only [map_mul, map_add, referenceUV_restrictedSourceDerivative, S, d, read, S₁₂] using
      congrArg (PowerSeries.map R.toRingHom) (referenceUV_couplingRestriction_twoSourceProduct Z hZ 0 1)
  have hSolve : S₁₂ = Q * read (d 0 (d 1 Z)) - read (d 0 S) * read (d 1 S) := by
    rw [hproduct, ← mul_assoc, hQ, one_mul, add_sub_cancel_right]
  have hFinite : Summable (fun r => ‖PowerSeries.coeff r (read (d 0 (d 1 Z)))‖) :=
    (hasSum_sum_of_ne_finset_zero (s := Finset.range K) fun r hr =>
      norm_eq_zero.mpr (hpoly r (not_lt.mp (Finset.mem_range.not.mp hr))).2.2).summable
  have hMixed : Summable (fun r => ‖PowerSeries.coeff r S₁₂‖) := by
    rw [hSolve]
    simp only [map_sub]
    exact ((tsum_coeff_mul_of_norm_summable _ _ hQnorm hFinite).1.add
      (tsum_coeff_mul_of_norm_summable _ _ (hsingle 0) (hsingle 1)).1).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have hW : scalarPart W.ordinary ≠ 0 := by
    simpa only [W, nativeUVRawWeight, one_mul] using hVac 1 (by norm_num [mem_closedBall, dist_zero_right])
  obtain ⟨hn, hZ₀, hZ₁, hZ₂, hZ₁₂⟩ := nativeUVRawPartition_eval D g L N w a
  have hSum : HasSum (fun r => PowerSeries.coeff r S₁₂) W.mixedLog := by
    refine W.mixedLog_eq_tsum_of_summable R.toRingHom Z hZ hW ?_
      hZ₀.tsum_eq hZ₁.tsum_eq hZ₂.tsum_eq hZ₁₂.tsum_eq
    intro P hP
    change P ∈ ({read Z, read (d 0 S), read (d 1 S), S₁₂} : Set (PowerSeries (Alg _))) at hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    obtain rfl | rfl | rfl | rfl := hP
    exacts [hn, hsingle 0, hsingle 1, hMixed]
  have hCoord (r : ℕ) : (basis _).coord u (PowerSeries.coeff r S₁₂) =
      nativeUVRawOrder D g L N r w a u := by
    simp only [S₁₂, read, d, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [referenceUV_coeff_restrictedTwoSourceDerivative S (by decide : (0 : Fin 2) ≠ 1)]
    let C := Matrix.diagonal (gmt20NativeUVCovariance (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) L N)
    let E := (gmt20NativeRestrictModes (gmt20NativeUVRadius N) (packet7InitialRadius D) L).comp phiEmbed
    have h := packet7C3_exponentialPartition_log_twoMarks_eq_cumulant C
      (packet7C3UVMarkedSplit _) (packet7C3_parityMap_markedSplit _)
      (nativeUVRawEvenInsertions D g L N w a) r
    have h' : (coeff (Finsupp.single none r + Finsupp.single (some 0) 1 +
        Finsupp.single (some 1) 1) S).val = _ := h
    change (basis _).coord u (E (coeff _ S).val) = _
    rw [h', map_smul, map_smul, smul_eq_mul]
    have hArgs : (fun j : Fin (r+2) => packet7C3UVMarkedSplit _
        (Fin.addCases (fun _ : Fin r => nativeUVRawEvenInsertions D g L N w a none)
          (fun k : Fin 2 => nativeUVRawEvenInsertions D g L N w a (some k)) j)) =
        fun j => splitAlg (substitute (Fin.addCases
          (fun _ : Fin r => nativeUVRawInsertions D g L N w a none)
          (fun k : Fin 2 => nativeUVRawInsertions D g L N w a (some k)) j)) := by
      funext j
      refine Fin.addCases ?_ ?_ j
      · intro k
        simp only [Fin.addCases_left, rawMarkedSplit_evenInsertions]
      · intro k
        simp only [Fin.addCases_right, rawMarkedSplit_evenInsertions]
    rw [hArgs]
    rfl
  let coord := (basis (irDim (packet7InitialRadius D) L)).coord u
  have hRead := hSum.map coord coord.continuous_of_finiteDimensional
  rw [nativeUVJointDensityMode_eq_rawMixedLog D g hL N]
  exact hRead.congr_fun fun r => (hCoord r).symm

end TiltedIsing.Impl.Reference
