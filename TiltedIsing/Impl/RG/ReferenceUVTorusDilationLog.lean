-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVAnchoredFamily
public import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPartitionSeries
public import TiltedIsing.Impl.RG.FiniteTorusPrescribedEvenBridge
import Mathlib.Tactic

/-! # Homogeneity of the selected Gaussian logarithm in the covariance (O2, route (b))

For an occurrence family with `k` contracted black–white pairs, the actual joint cumulant of
the insertions is homogeneous of degree `k` in the covariance: replacing `C` by `μ • C`
multiplies it by `μ^k`. The proof substitutes the black generators by `μ` times themselves
(`referenceUV_covarianceCumulant_linear`), so that each insertion is multiplied by `μ` to the
number of its black contracted slots; the cumulant is multilinear in the insertions
(`gaussianJointCumulantVertexMultilinear`), and the occurrence partition counts exactly `k`
black contracted slots in all insertions together. Through
`referenceUV_gaussianPartitionSeries_log_coeff` this is the homogeneity of the selected
logarithmic density `ReferenceUVSelectedCoefficient.logDensity`.

## Statement
* `referenceUV_gaussianCumulant_covariance_smul`,
 `ReferenceUVSelectedCoefficient.logDensity_eq_coord`,
 `ReferenceUVSelectedCoefficient.logCoord_covariance_smul`: helpers (no source line; Gaussian
 integration is homogeneous in the covariance). No premises beyond
 the displayed data; no constants.
-/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The black-scaling coefficients of the substitution. -/
private theorem blackScale_matrix {k : ℕ} (C : Matrix (Fin k) (Fin k) ℂ) (μ : ℂ) :
    (Matrix.of fun i j => ∑ a, ∑ b, (if i = a then μ else 0) * C a b *
      (if j = b then (1 : ℂ) else 0)) = μ • C := by
  ext i j
  simp [Matrix.smul_apply]

/-- The substitution scales the black generators by `μ` and fixes the white ones. -/
private theorem blackScale_physical {k t d : ℕ} (μ : ℂ) (e : Fin t → GeneratorSpace d)
    (j : Fin (k + k + t)) :
    ((firstStepGaussianLinearGeneratorMap (fun i a => if i = a then μ else 0)
        (fun i b => if i = b then (1 : ℂ) else 0)).prodMap
        (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
      (gaussianPhysicalSourceVectors id id e j) =
      (if j.val < k then μ else 1) • gaussianPhysicalSourceVectors id id e j := by
  refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j₁
    · simp [gaussianPhysicalSourceVectors, Fin.append_left]
    · have hi : ¬ (k + i.val < k) := by omega
      simp only [gaussianPhysicalSourceVectors, Fin.append_left, Fin.append_right,
        Fin.val_castAdd, Fin.val_natAdd, hi, ite_false, one_smul]
      simp
  · have hi : ¬ (k + k + j₂.val < k) := by omega
    simp [gaussianPhysicalSourceVectors, Fin.append_right, hi]

/-- Scaling the probes of an insertion pulls out the product over its word. -/
private theorem insertion_smul {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (occ : GaussianOccurrenceFamily V N) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a : Fin N → ℂ) (w : Fin N → M) (i : V) :
    occ.insertion (fun j => a j • w j) i = ((occ.words i).map a).prod • occ.insertion w i := by
  rw [occ.insertion_eq, occ.insertion_eq]
  have h : (fun j => a j • w j) ∘ (occ.words i).get =
      fun p => a ((occ.words i).get p) • w ((occ.words i).get p) := rfl
  rw [h, AlternatingMap.map_smul_univ]
  congr 1
  exact Fin.prod_univ_fun_getElem (occ.words i) a

/-- The black contracted slots of all insertions together number exactly `k`. -/
private theorem insertion_blackCount {V : Type*} [Fintype V] [LinearOrder V] {k t : ℕ}
    (occ : GaussianOccurrenceFamily V (k + k + t)) (μ : ℂ) :
    ∏ i, ((occ.words i).map (fun j : Fin (k + k + t) => if j.val < k then μ else 1)).prod =
      μ ^ k := by
  set a : Fin (k + k + t) → ℂ := fun j => if j.val < k then μ else 1
  have h₁ : ∏ i, ((occ.words i).map a).prod =
      (((Finset.univ.sort (· ≤ ·)).map occ.words).flatten.map a).prod := by
    have hp := (Finset.sort_perm_toList (Finset.univ : Finset V) (fun a b : V => a ≤ b)).map
      (fun i => ((occ.words i).map a).prod)
    rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_map,
      ← Finset.prod_map_toList, ← hp.prod_eq]
    rfl
  rw [h₁, (occ.partition.map a).prod_eq, ← Fin.prod_univ_def, Fin.prod_univ_add,
    Fin.prod_univ_add]
  have hb : ∀ i : Fin k, a (Fin.castAdd t (Fin.castAdd k i)) = μ := fun i => by
    simp [a, i.isLt]
  have hw : ∀ i : Fin k, a (Fin.castAdd t (Fin.natAdd k i)) = 1 := fun i => by
    simp [a]
  have he : ∀ i : Fin t, a (Fin.natAdd (k + k) i) = 1 := fun i => by
    simp only [a, Fin.val_natAdd]
    exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))
  simp only [hb, hw, he, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow,
    mul_one]

/-- **Homogeneity of the selected Gaussian cumulant.** For `k` contracted pairs, scaling the
covariance by `μ` scales the actual joint cumulant of the physical insertions by `μ^k`. -/
theorem referenceUV_gaussianCumulant_covariance_smul {V : Type*} [Fintype V] [LinearOrder V]
    {k t d : ℕ} (occ : GaussianOccurrenceFamily V (k + k + t)) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin k) (Fin k) ℂ) (μ : ℂ) :
    gaussianCovarianceJointCumulant (μ • C)
        (occ.insertion (gaussianPhysicalSourceVectors id id e)) =
      μ ^ k • gaussianCovarianceJointCumulant C
        (occ.insertion (gaussianPhysicalSourceVectors id id e)) := by
  set B : Fin k → Fin k → ℂ := fun i a => if i = a then μ else 0
  set W : Fin k → Fin k → ℂ := fun i b => if i = b then (1 : ℂ) else 0
  set a : Fin (k + k + t) → ℂ := fun j => if j.val < k then μ else 1
  set X := occ.insertion (gaussianPhysicalSourceVectors id id e)
  have hlin := referenceUV_covarianceCumulant_linear C B W X
  rw [blackScale_matrix C μ] at hlin
  rw [← hlin]
  have hX : (fun i => ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) (X i)) =
      fun i => ((occ.words i).map a).prod • X i := by
    funext i
    rw [GaussianOccurrenceFamily.insertion_map_linear]
    have hv : ((firstStepGaussianLinearGeneratorMap B W).prodMap
        (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) ∘
          gaussianPhysicalSourceVectors id id e =
        fun j => a j • gaussianPhysicalSourceVectors id id e j := by
      funext j
      exact blackScale_physical μ e j
    rw [hv, insertion_smul]
  rw [hX]
  unfold gaussianCovarianceJointCumulant
  simp only [map_smul]
  rw [← gaussianJointCumulantVertexMultilinear_apply,
    ← gaussianJointCumulantVertexMultilinear_apply,
    MultilinearMap.map_smul_univ, insertion_blackCount occ μ]

/-- The selected logarithmic density is the monomial coordinate of the actual joint cumulant
of the physical insertions at the occurrence covariance. -/
theorem ReferenceUVSelectedCoefficient.logDensity_eq_coord {X G I V : Type*}
    [MeasurableSpace X] [Fintype V] [LinearOrder V]
    (a : ReferenceUVSelectedCoefficient X G I V) (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (n : ℕ) (x : X) :
    a.logDensity L hL M h n x = (monomialBasis a.probeSize).coord a.monomial
      (gaussianCovarianceJointCumulant
        (referenceUV_torusOccurrenceCovariance L hL M h n a.blackChirality a.whiteChirality
          (a.blackPosition x) (a.whitePosition x))
        (a.occurrences.insertion (gaussianPhysicalSourceVectors id id (a.retainedProbes x)))) := by
  unfold ReferenceUVSelectedCoefficient.logDensity
  exact congrArg ((monomialBasis a.probeSize).coord a.monomial)
    (referenceUV_gaussianPartitionSeries_log_coeff (V := V) _ _ _)

/-- **Homogeneity of the selected logarithmic coordinate.** -/
theorem ReferenceUVSelectedCoefficient.logCoord_covariance_smul {X G I V : Type*}
    [MeasurableSpace X] [Fintype V] [LinearOrder V]
    (a : ReferenceUVSelectedCoefficient X G I V) (C : Matrix (Fin a.contractedPairs)
      (Fin a.contractedPairs) ℂ) (μ : ℂ) (x : X) :
    (monomialBasis a.probeSize).coord a.monomial (gaussianCovarianceJointCumulant (μ • C)
        (a.occurrences.insertion (gaussianPhysicalSourceVectors id id (a.retainedProbes x)))) =
      μ ^ a.contractedPairs * (monomialBasis a.probeSize).coord a.monomial
        (gaussianCovarianceJointCumulant C
          (a.occurrences.insertion
            (gaussianPhysicalSourceVectors id id (a.retainedProbes x)))) := by
  rw [referenceUV_gaussianCumulant_covariance_smul a.occurrences (a.retainedProbes x) C μ,
    map_smul, smul_eq_mul]

end TiltedIsing.Impl.RG
