-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVGaussianBBFLog
public import TiltedIsing.Impl.RG.ReferenceUVFormalLog
import Mathlib.Tactic

/-! # The Gaussian partition series before square-free truncation

The coefficient at a multi-index is the Gaussian expectation of the
ordered product of the corresponding exponential coefficients. Labels
can be polarized even when their insertion polynomials are identical.
-/

public section

namespace TiltedIsing.Impl.RG

open Classical Grassmann MvPowerSeries

/-- The coefficient state of the normalized Gaussian integral of the
product of the labeled exponentials, at all formal multi-indices. -/
@[expose] noncomputable def referenceUV_gaussianPartitionSeries
    {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) (hX : ∀ i, parityMap _ (X i) = X i) :
    MvPowerSeries V (Algebra.even d) :=
  fun a =>
    let factors := (a.support.sort (· ≤ ·)).map
      fun i => ((a i).factorial : ℂ)⁻¹ • X i ^ (a i)
    ⟨externalCovarianceFunctional C factors.prod,
      externalCovarianceFunctional_even _ _ <| parityMap_list_prod _ (fun _ h => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        simp only [map_smul, map_pow, hX i])⟩

@[simp] theorem referenceUV_labelIndex_support {V : Type*} (S : Finset V) :
    (referenceUV_labelIndex S).support = S := by
  ext i
  simp only [Finsupp.mem_support_iff, referenceUV_labelIndex_apply]
  by_cases h : i ∈ S <;> simp [h]

/-- Every labeled coefficient of the full partition series uses first
powers, so it is exactly the Gaussian moment on that subset of labels. -/
theorem referenceUV_gaussianPartitionSeries_squarefree
    {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) (hX : ∀ i, parityMap _ (X i) = X i)
    (S : Finset V) :
    coeff (referenceUV_labelIndex S) (referenceUV_gaussianPartitionSeries C X hX) =
      referenceUV_evenGaussianMoment C X hX S := by
  apply Subtype.ext
  rw [coeff_apply, referenceUV_gaussianPartitionSeries]
  change externalCovarianceFunctional C
    (((referenceUV_labelIndex S).support.sort (· ≤ ·)).map
      (fun i => (((referenceUV_labelIndex S) i).factorial : ℂ)⁻¹ •
        X i ^ ((referenceUV_labelIndex S) i))).prod = _
  rw [referenceUV_labelIndex_support]
  apply congrArg (externalCovarianceFunctional C)
  change (List.map _ (S.sort (· ≤ ·))).prod = (List.map X (S.sort (· ≤ ·))).prod
  congr 1
  apply List.map_congr_left
  intro i hi
  have hiS : i ∈ S := by simpa using hi
  simp [hiS]

/-- The full labeled log coefficient agrees with the same coefficient
computed directly from the complete interacting partition series. -/
theorem referenceUV_gaussianPartitionSeries_log_coeff
    {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) (hX : ∀ i, parityMap _ (X i) = X i) :
    ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_finiteLog (Fintype.card V)
        (referenceUV_gaussianPartitionSeries C X hX - 1)) : Algebra.even d) : Algebra d) =
      gaussianCovarianceJointCumulant C X := by
  classical
  have h₀ : referenceUV_evenGaussianMoment C X hX ∅ = 1 := by
    apply Subtype.ext
    change externalCovarianceFunctional C (((∅ : Finset V).sort (· ≤ ·)).map X).prod = 1
    rw [← gaussianOccurrenceLift_jointMoment, gaussianJointMoment_empty]
  have he : ∀ S : Finset V, referenceUV_labelIndex S = 0 ↔ S = ∅ := by
    intro S
    constructor
    · intro h
      simpa using congrArg Finsupp.support h
    · intro h
      subst S
      ext i
      simp
  have h := referenceUV_finiteLog_congr_squarefree
    (referenceUV_gaussianPartitionSeries C X hX - 1)
    (referenceUV_labeledIncrement (referenceUV_evenGaussianMoment C X hX)) (Fintype.card V)
    (fun S => by
      rw [map_sub, referenceUV_gaussianPartitionSeries_squarefree,
        referenceUV_labeledIncrement_coeff, coeff_one]
      by_cases hS : S = ∅
      · simp [hS, he, h₀]
      · simp [hS, he])
  rw [h]
  exact referenceUV_gaussianLogCoefficient_eq_cumulant C X hX

/-- The full partition series yields the BBF tree sum at an arbitrary
external monomial, before any spatial bounds or cutoffs in position. -/
theorem referenceUV_gaussianPartitionSeries_log_eq_markedTree
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (heven : ∀ i, Even (a.words i).length) (u : Finset (Fin (2 * d))) :
    (monomialBasis d).coord u
      ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
        (referenceUV_finiteLog (Fintype.card V)
          (referenceUV_gaussianPartitionSeries C
            (a.insertion (gaussianPhysicalSourceVectors b w e))
            (a.insertion_parityMap _ heven) - 1)) : Algebra.even d) : Algebra d) =
      gaussianMarkedTreeCoefficient a b w e C u := by
  rw [referenceUV_gaussianPartitionSeries_log_coeff, a.physical_tree_expansion b w e C heven]
  simp only [map_sum, gaussianMarkedTreeCoefficient]

end TiltedIsing.Impl.RG
