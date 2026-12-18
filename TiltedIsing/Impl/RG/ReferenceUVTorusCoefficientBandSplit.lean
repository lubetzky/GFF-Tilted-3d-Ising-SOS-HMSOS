-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVAnchoredFamily
public import TiltedIsing.Impl.RG.GrassmannGaussianAddition
import Mathlib.Tactic

/-! # Splitting the band in the anchored coefficient measures

Covariance addition acts on the entire labeled logarithm
before its position pushforward. The source positions and retained
fermions have the same coordinates on both sides.
-/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Every joint moment of the independent two-copy substitution
agrees with the original moment of the sum covariance. -/
theorem referenceUV_gaussianCumulant_split {m d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V]
    (C D : Matrix (Fin m) (Fin m) ℂ)
    (A : V → GaussianExternalAlgebra m d) :
    gaussianCovarianceJointCumulant (C+D) A =
      gaussianCovarianceJointCumulant (firstStepGaussianAdditionDirectSumCovariance C D)
        (fun i => ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap m d) (A i)) := by
  classical
  let T := ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap m d)
  have hm (S : Finset V) :
      externalCovarianceFunctional (C+D) ((S.sort (· ≤ ·)).map A).prod =
        externalCovarianceFunctional (firstStepGaussianAdditionDirectSumCovariance C D)
          ((S.sort (· ≤ ·)).map (T ∘ A)).prod := by
    rw [← List.map_map, ← map_list_prod]
    exact firstStepGaussianAddition_external C D _
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment]
  change _ = ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
    (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) •
      ∑ f : V → Fin r, if Function.Surjective f then
        (List.ofFn fun j : Fin r =>
          externalCovarianceFunctional (firstStepGaussianAdditionDirectSumCovariance C D)
            (((Finset.univ.filter fun i => f i = j).sort (· ≤ ·)).map (T ∘ A)).prod).prod
        else 0
  simp_rw [hm]

/-- Split a normalized spatial occurrence band at the prescribed
intermediate scale on the common Fourier carrier. -/
theorem referenceUV_torusOccurrenceCovariance_split
    {p : ℕ} (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n₁ n₂ : ℕ)
    (χ χ' : Fin p → Bool) (x y : Fin p → ℝ × ℝ) :
    referenceUV_torusOccurrenceCovariance L hL M h (n₁+n₂) χ χ' x y =
      referenceUV_torusOccurrenceCovariance L hL M h n₁ χ χ' x y +
        referenceUV_torusOccurrenceCovariance L hL M (h+n₁) n₂ χ χ' x y := by
  classical
  ext i j
  simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply, Matrix.add_apply]
  split_ifs with heq
  · simp only [referenceUV_spatialBand, Finset.sum_range_add]
    have htail (k : ℕ) : h + 1 + ((n₁ + k : ℕ) : ℤ) = h + (n₁ : ℤ) + 1 + (k : ℤ) := by
      push_cast
      ring
    simp only [htail, neg_add_rev]
    exact add_comm _ _
  · simp

variable {X G I V S : Type*} [MeasurableSpace X] [MeasurableSpace G]
  [AddCommGroup G] [Fintype V] [LinearOrder V]

/-- The selected density computed with two independent copies of the
integrated field, leaving surviving probe positions intact. -/
@[expose] noncomputable def ReferenceUVSelectedCoefficient.splitDensity
    (a : ReferenceUVSelectedCoefficient X G I V) (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n₁ n₂ : ℕ) (x : X) : ℂ :=
  let cov := fun (s : ℤ) (n : ℕ) =>
    referenceUV_torusOccurrenceCovariance L hL M s n a.blackChirality
      a.whiteChirality (a.blackPosition x) (a.whitePosition x)
  (monomialBasis a.probeSize).coord a.monomial
    (gaussianCovarianceJointCumulant
      (firstStepGaussianAdditionDirectSumCovariance (cov h n₁) (cov (h+n₁) n₂))
      (fun i => ExteriorAlgebra.map
        (firstStepGaussianAdditionExternalFieldMap a.contractedPairs a.probeSize)
        (a.occurrences.insertion (gaussianPhysicalSourceVectors id id (a.retainedProbes x)) i)))

/-- The entire fixed-degree coefficient measure agrees with its
independent-band computation on the same output frame. -/
theorem referenceUV_anchoredCoefficient_eq_splitBand
    (s : Finset S) (a : S → ReferenceUVSelectedCoefficient X G I V)
    (c : ℂ) (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n₁ n₂ : ℕ) (j : I) :
    referenceUV_anchoredCoefficient s a c L hL M h (n₁+n₂) j =
      c • ∑ i ∈ s, (((a i).measure.withDensity ((a i).splitDensity L hL M h n₁ n₂)
        (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ (a i).positions)) := by
  unfold referenceUV_anchoredCoefficient ReferenceUVSelectedCoefficient.anchoredLog
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  funext x
  simp only [ReferenceUVSelectedCoefficient.logDensity, ReferenceUVSelectedCoefficient.splitDensity]
  rw [referenceUV_gaussianPartitionSeries_log_coeff,
    referenceUV_torusOccurrenceCovariance_split, referenceUV_gaussianCumulant_split]

end TiltedIsing.Impl.RG
