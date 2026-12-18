-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCarrier
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

/-! # Free chiral factorization for variable sources -/

public section

open Classical TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Full density-source matrix for integral Fourier coefficients indexed by chirality. -/
@[expose] noncomputable def referenceLatticeCarrierChiralSourceMatrix
    (D : ReferenceLatticeCarrierDatum) (A : Bool → (ℤ × ℤ) → ℂ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) ℂ :=
  fun i j =>
    let a := referenceLatticeCarrierDecode D i
    let b := referenceLatticeCarrierDecode D j
    if a.1 = b.1 then D.densityNorm * A a.1 (a.2.1 - b.2.1) else 0

/-- The full finite free Gaussian integral factors into the two variable-source chiral
determinants. Both source arguments use integral Fourier coefficients. -/
theorem referenceLatticeCarrierChiralSourceIntegral_eq_mul
    (D : ReferenceLatticeCarrierDatum) (A : Bool → (ℤ × ℤ) → ℂ) :
    referenceDensityFiniteGaussianIntegral (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierChiralSourceMatrix D A)
        (referenceLatticeCarrierFullKernelDet_ne_zero D) =
      referenceLatticeCarrierChiralPartition D true (A true) *
        referenceLatticeCarrierChiralPartition D false (A false) := by
  let e : Fin (Fintype.card (ReferenceLatticeCarrierMode D)) × Bool ≃
      Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
    ((referenceLatticeCarrierEnumeration D).prodCongr (Equiv.refl Bool)).trans
      ((Equiv.prodComm _ _).trans (referenceLatticeCarrierFieldModeEquiv D))
  let r := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have decode (i : Fin (Fintype.card (ReferenceLatticeCarrierMode D))) (w : Bool) :
      referenceLatticeCarrierDecode D (e (i, w)) =
        (w, referenceLatticeCarrierEnumeration D i) := by
    simp [e, referenceLatticeCarrierDecode]
  have hA : r (referenceLatticeCarrierChiralSourceMatrix D A) =
      Matrix.blockDiagonal (fun w => referenceLatticeCarrierMultiplicationMatrix D (A w)) := by
    ext ⟨i, w⟩ ⟨j, v⟩
    change referenceLatticeCarrierChiralSourceMatrix D A (e (i, w)) (e (j, v)) = _
    simp [referenceLatticeCarrierChiralSourceMatrix, decode, Matrix.blockDiagonal_apply,
      referenceLatticeCarrierMultiplicationMatrix]
  have hG : r (referenceLatticeCarrierFullCovariance D) =
      Matrix.blockDiagonal (referenceLatticeCarrierCovarianceMatrix D) := by
    ext ⟨i, w⟩ ⟨j, v⟩
    change referenceLatticeCarrierFullCovariance D (e (i, w)) (e (j, v)) = _
    simp only [referenceLatticeCarrierFullCovariance, Matrix.diagonal_apply, e.injective.eq_iff,
      decode, Matrix.blockDiagonal_apply, referenceLatticeCarrierCovarianceMatrix, Prod.mk.injEq]
    by_cases h : w = v <;> simp [h]
  have hi : (referenceLatticeCarrierFullKernel D)⁻¹ = referenceLatticeCarrierFullCovariance D :=
    Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (referenceLatticeCarrierFullCovariance_det_ne_zero D))
  rw [referenceDensityFiniteGaussianIntegral_eq_det, hi,
    ← Matrix.det_reindexAlgEquiv (R := ℂ) ℂ e.symm]
  change (r _).det = _
  rw [map_sub, map_one, map_mul, hG, hA, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one,
    ← Matrix.blockDiagonal_sub, Matrix.det_blockDiagonal]
  simp [referenceLatticeCarrierChiralPartition_eq_det, mul_comm]

end TiltedIsing.Impl.RG
