-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneSectionReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionGaussianJets
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalAbsorption
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldAbsorptionLimit
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic

/-! # Connected correction orders of the pure compensator -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Grassmann Filter EMetric
open scoped Matrix Matrix.Norms.Operator ENNReal NNReal Topology FirstSourceGaussianBanach

noncomputable local instance diagonalOrdersRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance diagonalOrdersSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem shiftedResolvent_hasFPowerSeriesAt
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (B : A) :
    HasFPowerSeriesAt (fun t : ℂ => t • Ring.inverse (1 - t • B))
      (fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k)
        (match k with | 0 => 0 | j+1 => B^j)) 0 := by
  let p : FormalMultilinearSeries ℂ ℂ A := fun k =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin k)
      (match k with | 0 => 0 | j+1 => B^j)
  let r : ℝ≥0 := (1 + ‖B‖₊)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  have hrB : r * ‖B‖₊ ≤ 1 := by
    change (1 + ‖B‖₊)⁻¹ * ‖B‖₊ ≤ 1
    rw [inv_mul_le_one₀ (by positivity)]
    exact le_add_of_nonneg_left zero_le_one
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound_nnreal (r * max 1 ‖(1 : A)‖₊)
    intro k
    cases k with
    | zero =>
      have hm : ‖p 0‖₊ = ‖(0 : A)‖₊ :=
        NNReal.eq (ContinuousMultilinearMap.norm_mkPiRing _)
      rw [hm, nnnorm_zero, zero_mul]
      exact zero_le
    | succ j =>
      have hm : ‖p (j+1)‖₊ = ‖B^j‖₊ := by
        apply NNReal.eq
        exact ContinuousMultilinearMap.norm_mkPiRing _
      rw [hm]
      calc
        ‖B^j‖₊ * r^(j+1) = r * (‖B^j‖₊ * r^j) := by rw [pow_succ]; ac_rfl
        _ ≤ r * max 1 ‖(1 : A)‖₊ := by
          gcongr
          cases j with
          | zero => simp
          | succ j =>
            exact (mul_le_mul_of_nonneg_right (nnnorm_pow_le' B (Nat.succ_pos j)) zero_le).trans
              (by rw [← mul_pow, mul_comm ‖B‖₊ r]
                  exact (pow_le_one₀ zero_le hrB).trans (le_max_left _ _))
  refine ⟨r, hrad, ENNReal.coe_pos.mpr hr, ?_⟩
  intro t ht
  have ht' : ‖t‖₊ < r := by
    apply NNReal.coe_lt_coe.mp
    simpa only [coe_nnnorm, mem_ball_zero_iff, Metric.eball_coe] using ht
  have hn : ‖t • B‖ < 1 := by
    have h' : ‖t‖₊ * ‖B‖₊ < 1 := by
      by_cases hz : ‖B‖₊ = 0
      · simp [hz]
      · exact (mul_lt_mul_of_pos_right ht' (pos_iff_ne_zero.mpr hz)).trans_le hrB
    exact_mod_cast (show ‖t • B‖₊ < 1 by rwa [nnnorm_smul])
  have hs : HasSum (fun j : ℕ => (t • B)^j) (Ring.inverse (1 - t • B)) := by
    rw [NormedRing.inverse_one_sub _ hn]
    exact (summable_geometric_of_norm_lt_one hn).hasSum
  rw [zero_add, ← hasSum_nat_add_iff' 1]
  have hshift (j : ℕ) : p (j+1) (fun _ => t) = t • (t • B)^j := by
    simp only [p, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const,
      Finset.card_fin, smul_pow, smul_smul, pow_succ']
  have hz : p 0 (fun _ => t) = 0 := by simp [p]
  rw [Finset.sum_range_one]
  change HasSum (fun j : ℕ => p (j+1) (fun _ => t))
    (t • Ring.inverse (1 - t • B) - p 0 (fun _ => t))
  simpa only [hshift, hz, sub_zero] using hs.const_smul t

private theorem compensatorSchur_eq_rightInverse {n : ℕ} (C K : Matrix (Fin n) (Fin n) ℂ)
    (h : (1 + K.transpose * C).det ≠ 0) :
    K - K * (C * (1 + K.transpose * C)⁻¹).transpose * K =
      K * Ring.inverse (1 + C.transpose * K) := by
  let B : Matrix (Fin n) (Fin n) ℂ := 1 + C.transpose * K
  have hB : IsUnit B.det := by
    have hT : (1 + K.transpose * C).transpose = B := by
      simp [B, Matrix.transpose_mul]
    rw [← hT, Matrix.det_transpose, isUnit_iff_ne_zero]
    exact h
  have h₁ : B⁻¹ * (C.transpose * K) = 1 - B⁻¹ := by
    apply eq_sub_of_add_eq
    calc
      B⁻¹ * (C.transpose * K) + B⁻¹ = B⁻¹ * B := by
        rw [show B = 1 + C.transpose * K from rfl, mul_add, mul_one, add_comm]
      _ = 1 := B.nonsing_inv_mul hB
  simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_transpose]
  change K - K * (B⁻¹ * C.transpose) * K = K * Ring.inverse B
  rw [mul_assoc K, mul_assoc B⁻¹, h₁, mul_sub, mul_one, sub_sub_cancel,
    Matrix.nonsing_inv_eq_ringInverse]

private noncomputable def diagonalOrderBilinear {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Algebra n where
  toFun := bilinearForm n
  map_add' := bilinearForm_add
  map_smul' t M := by
    simp only [bilinearForm, Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul,
      smul_eq_mul]

private theorem compensator_normalizedLog_eq_bilinear_of_denominator {n : ℕ}
    (C K : Matrix (Fin n) (Fin n) ℂ) (h : (1 + K.transpose * C).det ≠ 0) :
    let Y := finiteVolumeShellMoment C LinearMap.id LinearMap.id
      (NormedSpace.exp (bilinearForm n K))
    finiteVolumeConnectedInteraction ((grassmannScalarPart n Y)⁻¹ • Y) =
      bilinearForm n (K * Ring.inverse (1 + C.transpose * K)) := by
  intro Y
  let A : Matrix (Fin n) (Fin n) ℂ := 1 + K.transpose * C
  let Q := K - K * (C * A⁻¹).transpose * K
  have hExp (L : Matrix (Fin n) (Fin n) ℂ) :
      bilinearExp n L = IsNilpotent.exp (bilinearForm n L) :=
    (bilinearExp_eq_finiteExp L le_rfl).trans
      (isNilpotent_exp_eq_finiteExp _ (bilinearForm_pow_eq_zero L)).symm
  have hY : Y = A.det • IsNilpotent.exp (bilinearForm n Q) := by
    have h' : Y = A.det • bilinearExp n Q := by
      dsimp only [Y]
      have heK : NormedSpace.exp (bilinearForm n K) = bilinearExp n K :=
        (finiteVolume_exp_eq_nilpotent_exp _ ⟨_, bilinearForm_pow_eq_zero K⟩).trans (hExp K).symm
      rw [heK]
      simpa only [A, Q, one_mul, shellMoment_one, mul_one] using
        vacuumPlanarSpatial_absorbField_of_denominator C K (1 : Algebra n) h
    rw [h', hExp]
  have hQ : IsNilpotent (bilinearForm n Q) := ⟨_, bilinearForm_pow_eq_zero Q⟩
  have haug : grassmannScalarPart n Y = A.det := by
    rw [hY, map_smul, grassmannScalarPart_eq_augmentation]
    change A.det * (ExteriorAlgebra.algebraMapInv : Algebra n →ₐ[ℂ] ℂ)
      (IsNilpotent.exp (bilinearForm n Q)) = A.det
    have hz := isNilpotent_iff_eq_zero.mp
      (hQ.map (ExteriorAlgebra.algebraMapInv : Algebra n →ₐ[ℂ] ℂ))
    rw [IsNilpotent.map_exp hQ, hz, IsNilpotent.exp_zero, mul_one]
  rw [haug, hY, smul_smul, inv_mul_cancel₀ h, one_smul,
    finiteVolumeConnectedInteraction_nilpotentExp _ hQ]
  exact congrArg (bilinearForm n) (compensatorSchur_eq_rightInverse C K h)

/-- The positive connected coefficient with `r+1` compensators on a
finite section is the bilinear chain with `r` intervening lower lines.
The lower covariance may be singular. The normalization removes only the
empty exterior coefficient, and the activity order retains every copy. -/
theorem uvResidualDiagonalSection_connectedOrder_eq_bilinearPower {n : ℕ}
    (C J : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) :
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id :
        GeneratorSpace n →ₗ[ℂ] GeneratorSpace n × GeneratorSpace n)).toLinearMap
    vacuumPlanarSpatial_positivePart n
      (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries E (bilinearForm n J)) (r+1)) =
      bilinearForm n (J * (-(C.transpose * J))^r) := by
  intro E
  let F := E.toContinuousLinearMap
  let Z (t : ℂ) := F (NormedSpace.exp (t • bilinearForm n J))
  let U (t : ℂ) := finiteVolumeConnectedInteraction ((grassmannScalarPart n (Z t))⁻¹ • Z t)
  obtain ⟨hZ, hTaylor⟩ := gaussianMoment_radialSeries F (bilinearForm n J)
  have hZ₀ : Z 0 = 1 := by
    simp only [Z, zero_smul, NormedSpace.exp_zero, F, LinearMap.coe_toContinuousLinearMap']
    simpa only [finiteVolumeShellMoment, E, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using
      (shellMoment_one C (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n))
  have hSeries : PowerSeries.mk (fun k => (k.factorial : ℂ)⁻¹ • iteratedDeriv k Z 0) =
      firstSourceExternalMomentSeries E (bilinearForm n J) := by
    ext k
    rw [PowerSeries.coeff_mk]
    exact hTaylor k
  have hU := uvSection_normalizedLog_radialTaylor Z hZ hZ₀ (r+1)
  simp only [hSeries] at hU
  change ((r+1).factorial : ℂ)⁻¹ • iteratedDeriv (r+1) U 0 = _ at hU
  have hRead : vacuumPlanarSpatial_positivePart n
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E (bilinearForm n J)) (r+1)) =
      ((r+1).factorial : ℂ)⁻¹ • iteratedDeriv (r+1) U 0 := by
    rw [hU, vacuumPlanarSpatial_positivePart, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  rw [hRead]
  let B := -(C.transpose * J)
  let left : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M => J * M
      map_add' := mul_add J
      map_smul' := fun t M => by simpa only [RingHom.id_apply] using Matrix.mul_smul J t M }
  let L := diagonalOrderBilinear.comp left
  let V (t : ℂ) := L (t • Ring.inverse (1 - t • B))
  obtain ⟨_, hR⟩ := shiftedResolvent_hasFPowerSeriesAt B
  have hV := L.toContinuousLinearMap.comp_hasFPowerSeriesOnBall hR
  have hUV : U =ᶠ[𝓝 0] V := by
    have hD : Continuous (fun t : ℂ => (1 + (t • J).transpose * C).det) := by fun_prop
    have hD₀ : (1 + ((0 : ℂ) • J).transpose * C).det ≠ 0 := by simp
    filter_upwards [hD.continuousAt.eventually_ne hD₀] with t ht
    have he := compensator_normalizedLog_eq_bilinear_of_denominator C (t • J) ht
    change U t = V t
    have hZ' : Z t = finiteVolumeShellMoment C LinearMap.id LinearMap.id
        (NormedSpace.exp (bilinearForm n (t • J))) := by
      unfold Z
      rw [show bilinearForm n (t • J) = t • bilinearForm n J from
        diagonalOrderBilinear.map_smul t J]
      rfl
    simpa only [U, hZ', V, L, left, LinearMap.comp_apply, LinearMap.coe_mk, Matrix.transpose_smul,
      AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul, smul_neg, sub_neg_eq_add, B,
      diagonalOrderBilinear] using he
  rw [hUV.iteratedDeriv_eq]
  have hd := hV.factorial_smul 1 (r+1)
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hd
  change (r+1).factorial • L (ContinuousMultilinearMap.mkPiRing ℂ (Fin (r+1))
    (B^r) (fun _ => 1)) = iteratedDeriv (r+1) V 0 at hd
  rw [← hd, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (by exact_mod_cast (r+1).factorial_ne_zero)]
  simp [ContinuousMultilinearMap.mkPiRing_apply, L, left, B, diagonalOrderBilinear]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
