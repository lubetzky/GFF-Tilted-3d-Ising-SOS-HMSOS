-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVGaussianParity
public import TiltedIsing.Impl.RG.ReferenceUVLabeledLog
public import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.Tactic

/-! # The finite-probe Gaussian logarithm and the signed BBF formula

Use a separate formal label for each insertion, including repeated
physical source directions. The surviving Grassmann coefficients lie
in the even subalgebra. Scalar connected coefficients are retained.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical Grassmann

/-- A product of parity-fixed insertions is fixed by parity. -/
theorem parityMap_list_prod {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : List (ExteriorAlgebra ℂ M)) (hL : ∀ x ∈ L, parityMap M x = x) :
    parityMap M L.prod = L.prod := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.prod_cons, map_mul, hL x List.mem_cons_self,
      ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))]

/-- The coefficient of a square-free source monomial in the unlogged
Gaussian generating integral, with all surviving probes retained. -/
@[expose] noncomputable def referenceUV_evenGaussianMoment {n d : ℕ} {V : Type*}
    [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) (hX : ∀ i, parityMap _ (X i) = X i)
    (S : Finset V) : Algebra.even d :=
  ⟨externalCovarianceFunctional C ((S.sort (· ≤ ·)).map X).prod,
    externalCovarianceFunctional_even _ _ <|
      parityMap_list_prod _ (fun _ h => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        exact hX i)⟩

/-- The full labeled log coefficient of the finite Gaussian integral,
viewed in the ambient exterior algebra. -/
@[expose] noncomputable def referenceUV_gaussianLogCoefficient {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) (hX : ∀ i, parityMap _ (X i) = X i) : Algebra d :=
  (MvPowerSeries.coeff (referenceUV_labelIndex (Finset.univ : Finset V))
    (referenceUV_finiteLog (Fintype.card V)
      (referenceUV_labeledIncrement (referenceUV_evenGaussianMoment C X hX))) : Algebra.even d)

/-- The actual finite Gaussian logarithmic coefficient is the actual
covariance cumulant at every covariance, including singular masks. -/
theorem referenceUV_gaussianLogCoefficient_eq_cumulant {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) (hX : ∀ i, parityMap _ (X i) = X i) :
    referenceUV_gaussianLogCoefficient C X hX = gaussianCovarianceJointCumulant C X := by
  unfold referenceUV_gaussianLogCoefficient
  rw [referenceUV_labeledLog_coeff]
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment]
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  refine Finset.sum_congr ?_ ?_
  · ext f
    simp only [Finset.mem_univ]
  intro f _
  split_ifs
  · rw [← List.prod_ofFn]
    exact (map_list_prod (Algebra.even d).val _).trans (by rw [List.map_ofFn]; rfl)
  · rfl

/-- Every complete occurrence vertex with an even number of fields
is fixed by parity, for arbitrary surviving probe vectors. -/
theorem GaussianOccurrenceFamily.insertion_parityMap
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (a : GaussianOccurrenceFamily V N) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : Fin N → M) (heven : ∀ i, Even (a.words i).length) (i : V) :
    parityMap M (a.insertion v i) = a.insertion v i := by
  rw [a.insertion_eq, parityMap_ιMulti, (heven i).neg_one_pow, one_smul]

/-- The external coefficient of the log of a labeled finite-probe
Gaussian integral is the signed marked BBF tree sum. The exterior
vectors in the retained slots are arbitrary. -/
theorem referenceUV_gaussianLogCoefficient_eq_markedTree
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (heven : ∀ i, Even (a.words i).length) (externalMonomial : Finset (Fin (2 * d))) :
    (monomialBasis d).coord externalMonomial
      (referenceUV_gaussianLogCoefficient C
        (a.insertion (gaussianPhysicalSourceVectors b w e))
        (a.insertion_parityMap _ heven)) =
      gaussianMarkedTreeCoefficient a b w e C externalMonomial := by
  rw [referenceUV_gaussianLogCoefficient_eq_cumulant, a.physical_tree_expansion b w e C heven]
  simp only [map_sum, gaussianMarkedTreeCoefficient]

end TiltedIsing.Impl.RG
