-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianCarrier
public import TiltedIsing.Impl.RG.ReferenceLatticeWardChiralFactor
import TiltedIsing.Impl.RG.ReferenceLatticeInteractingBridge
import TiltedIsing.Impl.Grassmann.Relabel
import Mathlib.Tactic

/-! # Integral Fourier coefficients of the finite Gaussian auxiliary field -/

public section

open Classical MeasureTheory TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Integral Fourier coefficients of the carrier's actual source list. Repeated labels contribute
additively, including when several independent source amplitudes use the same label. -/
@[expose] noncomputable def referenceLatticeWardSourceCoefficient (J : ReferenceDensityTorusSource)
    (ω : Bool) (p : ℤ × ℤ) : ℂ :=
  ∑ j ∈ J, if j.chirality = ω ∧ j.momentum = p then j.coefficient else 0

/-- Integral Fourier coefficients of the auxiliary field. The (+) field at (p) and the
(-) field at (-p) use conjugate Gaussian coordinates before multiplication by (alpha). -/
@[expose] noncomputable def referenceLatticeWardAuxiliaryCoefficient (D : ReferenceLatticeCarrierDatum)
    (V : ℝ) (s : (ℤ × ℤ) → ℝ) (x : ReferenceLatticeWardGaussianCoordinate D → ℝ)
    (ω : Bool) (p : ℤ × ℤ) : ℂ :=
  ∑ i : Fin (Fintype.card (ReferenceLatticeWardDifference D)),
    let q := (referenceLatticeWardDifferenceEnumeration D i).val
    if (if ω then q else -q) = p then
      (referenceLatticeWardAuxiliaryScale V s q : ℂ) *
        ((x (.inl i) : ℂ) + (if ω then Complex.I else -Complex.I) * (x (.inr i) : ℂ))
    else 0

private noncomputable def referenceLatticeWardBilinearMap (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Algebra n where
  toFun := bilinearForm n
  map_add' := bilinearForm_add
  map_smul' := referenceLattice_bilinearForm_smul

private theorem referenceLatticeWardSourceCoefficient_matrix (D : ReferenceLatticeCarrierDatum)
    (J : ReferenceDensityTorusSource) :
    (∑ j ∈ J, j.coefficient • referenceLatticeCarrierDensityMatrix D j.chirality j.momentum) =
      referenceLatticeCarrierChiralSourceMatrix D (referenceLatticeWardSourceCoefficient J) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, referenceLatticeCarrierDensityMatrix,
    referenceLatticeCarrierChiralSourceMatrix, referenceLatticeWardSourceCoefficient]
  split_ifs with h
  · simp [h, Finset.mul_sum, mul_ite, mul_comm, eq_comm, Prod.sub_def]
  · apply Finset.sum_eq_zero
    intro a ha
    have h' : ¬ ((referenceLatticeCarrierDecode D i).1 = a.chirality ∧
        (referenceLatticeCarrierDecode D j).1 = a.chirality) :=
      fun h' => h (h'.1.trans h'.2.symm)
    have h'' : ¬ ((referenceLatticeCarrierDecode D i).1 = a.chirality ∧
        (referenceLatticeCarrierDecode D j).1 = a.chirality ∧
        ((referenceLatticeCarrierDecode D i).2.val.1 - (referenceLatticeCarrierDecode D j).2.val.1,
          (referenceLatticeCarrierDecode D i).2.val.2 - (referenceLatticeCarrierDecode D j).2.val.2) =
            a.momentum) :=
      fun ha => h' ⟨ha.1, ha.2.1⟩
    rw [ite_eq_right h'', smul_zero]

private theorem referenceLatticeWardAuxiliaryCoefficient_matrix (D : ReferenceLatticeCarrierDatum)
    (V : ℝ) (s : (ℤ × ℤ) → ℝ) (α : ℂ) (x : ReferenceLatticeWardGaussianCoordinate D → ℝ) :
    (∑ i, (x i : ℂ) • referenceLatticeWardAuxiliaryMatrix D V s α i) =
      referenceLatticeCarrierChiralSourceMatrix D
        (fun ω p => α * referenceLatticeWardAuxiliaryCoefficient D V s x ω p) := by
  ext i j
  rw [Fintype.sum_sum_type]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    referenceLatticeWardAuxiliaryMatrix, Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply,
    referenceLatticeCarrierChiralSourceMatrix, referenceLatticeWardAuxiliaryCoefficient,
    referenceLatticeCarrierDensityMatrix, smul_eq_mul]
  cases hi : (referenceLatticeCarrierDecode D i).1 <;>
    cases hj : (referenceLatticeCarrierDecode D j).1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
      and_false, ↓reduceIte, zero_add, add_zero, sub_zero, zero_sub, mul_zero,
      Finset.sum_const_zero]
  all_goals
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Prod.sub_def]
    apply Finset.sum_congr rfl
    intro k _
    simp only [eq_comm (a := ((referenceLatticeCarrierDecode D i).2.val.1 -
      (referenceLatticeCarrierDecode D j).2.val.1,
      (referenceLatticeCarrierDecode D i).2.val.2 -
        (referenceLatticeCarrierDecode D j).2.val.2))]
    split_ifs <;> ring

/-- The finite Gaussian integral of the two free determinants equals the interacting partition for
any nonnegative oriented Fourier weights. The minus signs in the determinant source arguments
implement the carrier's positive Grassmann source convention. -/
theorem referenceLatticeCarrierPartition_eq_gaussian_chiralDeterminants
    (D : ReferenceLatticeCarrierDatum) (V : ℝ) (hV : 0 ≤ V) (hDV : D.volume = (V : ℂ))
    (s : (ℤ × ℤ) → ℝ) (hs : ∀ p, 0 ≤ s p) (α : ℂ) (J : ReferenceDensityTorusSource) :
    let A := fun x ω p => -(referenceLatticeWardSourceCoefficient J ω p +
      α * referenceLatticeWardAuxiliaryCoefficient D V s x ω p)
    let f := fun x => referenceLatticeCarrierChiralPartition D true (A x true) *
      referenceLatticeCarrierChiralPartition D false (A x false)
    Integrable f (referenceLatticeWardGaussianMeasure _) ∧
      referenceLatticeCarrierPartition D (α ^ 2) (fun p => (s p : ℂ)) J =
        ∫ x, f x ∂referenceLatticeWardGaussianMeasure _ := by
  intro A f
  have h := referenceLatticeCarrierPartition_eq_integral_auxiliarySource D V hV hDV s hs α J
  have hcompare (x : ReferenceLatticeWardGaussianCoordinate D → ℝ) :
      gaussianExpectation (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D)
        (IsNilpotent.exp (referenceLatticeWardSampleInsertion D V s α x +
          referenceLatticeCarrierSourceInsertion D J)) = f x := by
    change _ = referenceLatticeCarrierChiralPartition D true (A x true) *
      referenceLatticeCarrierChiralPartition D false (A x false)
    rw [← referenceLatticeCarrierChiralSourceIntegral_eq_mul D (A x),
      referenceDensityFiniteGaussianIntegral]
    congr 1
    have hm : referenceLatticeWardSampleInsertion D V s α x +
        referenceLatticeCarrierSourceInsertion D J =
        bilinearForm _ (-(referenceLatticeCarrierChiralSourceMatrix D (A x))) := by
      let L := referenceLatticeWardBilinearMap (Fintype.card (ReferenceLatticeCarrierFieldMode D))
      change (∑ i, (x i : ℂ) • L (referenceLatticeWardAuxiliaryMatrix D V s α i)) +
        (∑ j ∈ J, j.coefficient • L (referenceLatticeCarrierDensityMatrix D j.chirality j.momentum))
        = L (-(referenceLatticeCarrierChiralSourceMatrix D (A x)))
      simp_rw [← map_smul, ← map_sum]
      rw [← map_add, referenceLatticeWardAuxiliaryCoefficient_matrix,
        referenceLatticeWardSourceCoefficient_matrix]
      congr 1
      ext i j
      by_cases hij : (referenceLatticeCarrierDecode D i).1 = (referenceLatticeCarrierDecode D j).1
      · simp [referenceLatticeCarrierChiralSourceMatrix, A, hij, mul_add, add_comm]
      · simp [referenceLatticeCarrierChiralSourceMatrix, hij]
    rw [hm]
    exact isNilpotent_exp_eq_finiteExp _ (bilinearForm_pow_eq_zero _)
  simpa only [hcompare] using h

end TiltedIsing.Impl.RG
