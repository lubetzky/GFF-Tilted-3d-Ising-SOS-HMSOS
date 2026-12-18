-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.RG.ReferenceLatticeUVNaturality
public import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
import Mathlib.Tactic

/-! # Projected Gaussian formal-log readout for arbitrary covariance -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann MvPowerSeries
open scoped FirstSourceGaussianBanach

/-- The full-label formal logarithm of a normalized Gaussian partition is its
joint cumulant, for an arbitrary finite covariance and retained fields. -/
theorem referenceLatticeUV_gaussianFormalLog_fullLabel_eq_cumulant
    {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) (hX : ∀ i, parityMap _ (X i) = X i) :
    ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceLog (referenceUV_gaussianPartitionSeries C X hX)) :
      Algebra.even d) : Algebra d) = gaussianCovarianceJointCumulant C X := by
  have hzero : (referenceUV_gaussianPartitionSeries C X hX).constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    have hindex : referenceUV_labelIndex (∅ : Finset V) = 0 := by
      ext i
      simp [referenceUV_labelIndex_apply]
    rw [← hindex, referenceUV_gaussianPartitionSeries_squarefree]
    apply Subtype.ext
    change externalCovarianceFunctional C (((∅ : Finset V).sort (· ≤ ·)).map X).prod = 1
    rw [← gaussianOccurrenceLift_jointMoment, gaussianJointMoment_empty]
  rw [referenceUV_formalSourceLog_coeff_eq_finiteLog _ hzero _ (Fintype.card V)]
  · exact referenceUV_gaussianPartitionSeries_log_coeff C X hX
  · rw [Finsupp.degree_eq_sum]
    simp [referenceUV_labelIndex_apply]

/-- The full-label logarithmic coefficient after projection is obtained by
mapping the identity-substitution cumulant. -/
theorem referenceLatticeUV_gaussianFormalLog_projection
    {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (X : V → Algebra n)
    (hX : ∀ i, GrassmannEven (X i)) :
    let Y := fun i => referenceUV_externalSubstitution P (X i)
    let hY : ∀ i, parityMap _ (Y i) = Y i := fun i => by
      rw [referenceUV_externalSubstitution_parityMap, (grassmannEven_iff_parityMap _).mp (hX i)]
    ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceLog (referenceUV_gaussianPartitionSeries C Y hY)) :
      Algebra.even d) : Algebra d) =
      ExteriorAlgebra.map P (gaussianCovarianceJointCumulant C
        (fun i => referenceUV_externalSubstitution LinearMap.id (X i))) := by
  dsimp only
  rw [referenceLatticeUV_gaussianFormalLog_fullLabel_eq_cumulant,
    referenceLatticeUV_jointCumulant_substitution_map]

/-- Every exterior coordinate of the formal logarithm has the finite BBF
marked-tree expansion for an arbitrary covariance. -/
theorem referenceLatticeUV_gaussianFormalLog_eq_markedTree
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (heven : ∀ i, Even (a.words i).length) (u : Finset (Fin (2 * d))) :
    (monomialBasis d).coord u
      ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
        (referenceUV_formalSourceLog (referenceUV_gaussianPartitionSeries C
          (a.insertion (gaussianPhysicalSourceVectors b w e))
          (a.insertion_parityMap _ heven))) : Algebra.even d) : Algebra d) =
      gaussianMarkedTreeCoefficient a b w e C u := by
  rw [referenceLatticeUV_gaussianFormalLog_fullLabel_eq_cumulant,
    a.physical_tree_expansion b w e C heven]
  simp only [map_sum, gaussianMarkedTreeCoefficient]

end TiltedIsing.Impl.RG
