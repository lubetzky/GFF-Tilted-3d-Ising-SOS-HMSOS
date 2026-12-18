-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumNormalizedReadout
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import TiltedIsing.Impl.Grassmann.Relabel
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # Reconstruct the normalized finite interaction from connected orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarConnectedRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarConnectedSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The centered sum of the finite connected orders is the interaction
defined by dividing the Gaussian polynomial by its vacuum and then
taking the finite Grassmann logarithm. Normalization removes exactly
the scalar of the full connected series. -/
theorem vacuumPlanarWindow_normalizedInteraction_eq_centeredOrders_of_summable
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {m : ℕ}
    (F : A →L[ℂ] Algebra m) (hF : F 1 = 1) (X : A) :
    let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap X)
    let Z := F (NormedSpace.exp X)
    let L := ∑' k, c k
    let a := grassmannScalarPart m
    Summable (fun k => ‖c k‖) →
    (∀ k, GrassmannEven (c k)) →
    a Z = Complex.exp (a L) ∧
      finiteVolumeConnectedInteraction ((a Z)⁻¹ • Z) = L - a L • 1 := by
  intro c Z L a hsum hEven
  have hExp : NormedSpace.exp L = Z :=
    @firstSourceFunctional_exp_log_of_summable A (Algebra m) _ _ _
      (FirstSourceGaussianBanach.externalRing m) (FirstSourceGaussianBanach.externalOne m)
      (FirstSourceGaussianBanach.externalAlgebra m) (FirstSourceGaussianBanach.externalComplete m)
      F hF X hsum
  let P := parityMap (GeneratorSpace m)
  have hLEven : GrassmannEven L := by
    rw [grassmannEven_iff_parityMap]
    change P L = L
    exact ((hsum.of_norm.hasSum.map P P.toLinearMap.continuous_of_finiteDimensional).congr_fun
      (fun k => ((grassmannEven_iff_parityMap _).mp (hEven k)).symm)).unique hsum.of_norm.hasSum
  let V := L - a L • 1
  have hV : IsNilpotent V := by
    apply grassmannEven_zeroScalar_isNilpotent
    · rw [grassmannEven_iff_parityMap, map_sub, map_smul, map_one,
        (grassmannEven_iff_parityMap _).mp hLEven]
    · rw [map_sub, map_smul, referenceUV_scalarPart_one, smul_eq_mul, mul_one, sub_self]
  have hL : L = a L • 1 + V := by unfold V; abel
  have hComm : Commute (a L • 1) V := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  have hScalarExp : NormedSpace.exp (a L • 1 : Algebra m) =
      algebraMap ℂ (Algebra m) (Complex.exp (a L)) := by
    rw [← Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Algebra m) (a L)).symm
  let vacuumPlanarWindowRat : NormedAlgebra ℚ (Algebra m) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hAdd : NormedSpace.exp (a L • 1 + V) =
      NormedSpace.exp (a L • 1) * NormedSpace.exp V := NormedSpace.exp_add_of_commute hComm
  have hNil : NormedSpace.exp V = IsNilpotent.exp V := finiteVolume_exp_eq_nilpotent_exp V hV
  rw [hL, hAdd, hScalarExp, hNil, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hExp
  have hScalar : a (IsNilpotent.exp V) = 1 := by
    change grassmannScalarPart m (IsNilpotent.exp V) = 1
    rw [grassmannScalarPart_eq_augmentation]
    change ExteriorAlgebra.algebraMapInv (IsNilpotent.exp V) = _
    rw [IsNilpotent.map_exp hV]
    have hz := hV.map (ExteriorAlgebra.algebraMapInv : Algebra m →ₐ[ℂ] ℂ)
    rw [isNilpotent_iff_eq_zero.mp hz, IsNilpotent.exp_zero]
  have hz : a Z = Complex.exp (a L) := by rw [← hExp, map_smul, hScalar, smul_eq_mul, mul_one]
  refine ⟨hz, ?_⟩
  rw [hz, ← hExp, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]
  exact finiteVolumeConnectedInteraction_nilpotentExp V hV

/-- The positive-degree correction orders, evaluated by the native shell,
give the exact normalized vacuum at the finite covariance section. This
uses the correction and compensator on the same generator space. -/
theorem vacuumPlanarWindow_shellVacuum_eq_correctedOrders_of_summable
    {m : ℕ} (C H : Matrix (Fin m) (Fin m) ℂ) (U : Algebra m) :
    let F : Algebra m →L[ℂ] Algebra m := ((externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap).toContinuousLinearMap
    let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap U)
    let Z := finiteVolumeShellMoment C LinearMap.id LinearMap.id (NormedSpace.exp U)
    let L := ∑' k, c k
    let a := grassmannScalarPart m
    Summable (fun k => ‖c k‖) →
    (∀ k, GrassmannEven (c k)) →
    a Z ≠ 0 ∧ gaussianCovarianceFunctional H
      (IsNilpotent.exp (finiteVolumeConnectedInteraction ((a Z)⁻¹ • Z))) =
        gaussianCovarianceFunctional H (IsNilpotent.exp (L - a L • 1)) := by
  intro F c Z L a hsum hEven
  have hF : F 1 = 1 := by
    change externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id) 1) = 1
    rw [map_one]
    simp [← externalCovarianceFunctional_doubled]
  have h := vacuumPlanarWindow_normalizedInteraction_eq_centeredOrders_of_summable F hF U hsum hEven
  change a Z = Complex.exp (a L) ∧
    finiteVolumeConnectedInteraction ((a Z)⁻¹ • Z) = L - a L • 1 at h
  exact ⟨h.1.trans_ne (Complex.exp_ne_zero _), congrArg (fun V =>
    gaussianCovarianceFunctional H (IsNilpotent.exp V)) h.2⟩

/-- On the common finite section, composing the full outer connected sum,
the actual diagonal compensator and the full correction connected sum
recovers the normalized native-shell vacuum of the original polynomial. -/
theorem vacuumPlanarSectionRatio_eq_correctedConnectedOrders_of_summable
    {n m : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (w : Fin m → Fin 2) (q : Fin m → ℝ × ℝ)
    (fast : Matrix (Fin n) (Fin n) ℂ) (B W : Fin n → Fin m → ℂ) (X : Algebra n) :
    let lift := firstStepGaussianLinearGeneratorMap B W
    let C := Matrix.diagonal (fun i => vacuumPlanarSectionDiagonal O 0 (w i) (q i))
    let H := Matrix.diagonal (fun i => adaptedInfraredShellMultiplier
      (physicalNativeShellChart (movingNativeChart O)) 0 (w i) (q i))
    let J := Matrix.diagonal fun i => vacuumPlanarSectionJet P (w i) (q i)
    let E₀ := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod lift)).toLinearMap
    let E₁ := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    let c₀ := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E₀ X)
    let L₀ := ∑' k, c₀ k
    let a := grassmannScalarPart m
    let U := L₀ - a L₀ • 1 + bilinearForm m J
    let c₁ := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E₁ U)
    let L₁ := ∑' k, c₁ k
    Summable (fun k => ‖c₀ k‖) → (∀ k, GrassmannEven (c₀ k)) →
    Summable (fun k => ‖c₁ k‖) → (∀ k, GrassmannEven (c₁ k)) →
    vacuumPlanarSectionRatio P O w q fast B W (NormedSpace.exp X) =
      gaussianCovarianceFunctional H (IsNilpotent.exp (L₁ - a L₁ • 1)) := by
  intro lift C H J E₀ E₁ c₀ L₀ a U c₁ L₁ h₀ h₀Even h₁ h₁Even
  let E₀c : Algebra n →L[ℂ] Algebra m := E₀.toContinuousLinearMap
  have hE₀ : E₀c 1 = 1 := by
    change externalCovarianceFunctional fast (ExteriorAlgebra.map (LinearMap.id.prod lift) 1) = 1
    rw [map_one]
    simp [← externalCovarianceFunctional_doubled]
  let Y := finiteVolumeShellMoment fast LinearMap.id lift (NormedSpace.exp X)
  have hOuter := vacuumPlanarWindow_normalizedInteraction_eq_centeredOrders_of_summable
    E₀c hE₀ X h₀ h₀Even
  have hY : a Y = Complex.exp (a L₀) ∧
      finiteVolumeConnectedInteraction ((a Y)⁻¹ • Y) = L₀ - a L₀ • 1 := hOuter
  have hYEven : GrassmannEven Y := by
    have hExp : NormedSpace.exp L₀ = Y :=
      @firstSourceFunctional_exp_log_of_summable (Algebra n) (Algebra m)
        (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalAlgebra n)
        (FirstSourceGaussianBanach.externalComplete n) (FirstSourceGaussianBanach.externalRing m)
        (FirstSourceGaussianBanach.externalOne m) (FirstSourceGaussianBanach.externalAlgebra m)
        (FirstSourceGaussianBanach.externalComplete m) E₀c hE₀ X h₀
    rw [← hExp, grassmannEven_iff_parityMap]
    let R := parityMap (GeneratorSpace m)
    have hL₀ : R L₀ = L₀ :=
      ((h₀.of_norm.hasSum.map R R.toLinearMap.continuous_of_finiteDimensional).congr_fun
        (fun k => ((grassmannEven_iff_parityMap _).mp (h₀Even k)).symm)).unique h₀.of_norm.hasSum
    let vacuumPlanarOuterRat : NormedAlgebra ℚ (Algebra m) := NormedAlgebra.restrictScalars ℚ ℂ _
    change R (NormedSpace.exp L₀) = NormedSpace.exp L₀
    have hMap : R (NormedSpace.exp L₀) = NormedSpace.exp (R L₀) :=
      NormedSpace.map_exp R R.toLinearMap.continuous_of_finiteDimensional L₀
    exact hMap.trans (congrArg NormedSpace.exp hL₀)
  have hYn : a Y ≠ 0 := hY.1.trans_ne (Complex.exp_ne_zero _)
  have hScalar : a ((a Y)⁻¹ • Y) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hYn]
  have hNYEven : GrassmannEven ((a Y)⁻¹ • Y) := hYEven.smul _
  obtain ⟨hNil, hEX⟩ := finiteVolume_exp_connectedInteraction ((a Y)⁻¹ • Y) hNYEven hScalar
  rw [hY.2] at hNil hEX
  have hYrestore : Y = a Y • IsNilpotent.exp (L₀ - a L₀ • 1) := by
    rw [hEX, smul_smul, mul_inv_cancel₀ hYn, one_smul]
  let V := L₀ - a L₀ • 1
  have hB : IsNilpotent (bilinearForm m J) := ⟨_, bilinearForm_pow_eq_zero J⟩
  have hComm : Commute V (bilinearForm m J) := (bilinearForm_commute J V).symm
  have hAdd : IsNilpotent U := hComm.isNilpotent_add hNil hB
  have hJ : bilinearExp m J = IsNilpotent.exp (bilinearForm m J) := by
    exact (bilinearExp_eq_finiteExp J (Nat.le_refl (m+1))).trans
      (isNilpotent_exp_eq_finiteExp _ (bilinearForm_pow_eq_zero J)).symm
  let vacuumPlanarCorrectionRat : NormedAlgebra ℚ (Algebra m) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hProduct : Y * bilinearExp m J = a Y • NormedSpace.exp U := by
    calc
      _ = (a Y • IsNilpotent.exp V) * bilinearExp m J :=
        congrArg (fun f => f * bilinearExp m J) hYrestore
      _ = a Y • (IsNilpotent.exp V * IsNilpotent.exp (bilinearForm m J)) := by
        rw [hJ, smul_mul_assoc]
      _ = a Y • NormedSpace.exp U := by
        rw [finiteVolume_exp_eq_nilpotent_exp U hAdd]
        exact congrArg (a Y • ·) (IsNilpotent.exp_add_of_commute hComm hNil hB).symm
  let Z := finiteVolumeShellMoment C LinearMap.id LinearMap.id (Y * bilinearExp m J)
  let Z' := finiteVolumeShellMoment C LinearMap.id LinearMap.id (NormedSpace.exp U)
  have hZ : Z = a Y • Z' := by
    unfold Z Z'
    rw [hProduct]
    exact E₁.map_smul _ _
  obtain ⟨_, hR⟩ := vacuumPlanarWindow_shellVacuum_eq_correctedOrders_of_summable C H U h₁ h₁Even
  have hNormalized : (a Z)⁻¹ • Z = (a Z')⁻¹ • Z' := by
    rw [hZ, map_smul, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hYn,
      mul_one]
  change gaussianCovarianceFunctional H
    (IsNilpotent.exp (finiteVolumeConnectedInteraction ((a Z)⁻¹ • Z))) = _
  rw [hNormalized]
  exact hR

end TiltedIsing.Impl.RG.Packet3

