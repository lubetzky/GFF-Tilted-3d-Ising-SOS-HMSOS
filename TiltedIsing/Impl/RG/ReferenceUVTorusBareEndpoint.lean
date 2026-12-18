-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import TiltedIsing.Impl.RG.ReferenceUVTorusIntegratedReadout
import Mathlib.Tactic

/-! # Connected coefficients at the empty UV band

 The induction starts with the bare action. A connected
coefficient with at least two bare vertices has at least one marked
tree edge. With no integrated covariance it therefore vanishes.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem contractionCovarianceProduct_zero_of_edges {p m : ℕ} (hm : 0 < m)
    (H : ContractionHistory p m) :
    contractionCovarianceProduct (0 : Matrix (Fin p) (Fin p) ℂ) H = 0 := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m =>
    cases p with
    | zero => exact nomatch H
    | succ p =>
      rcases H with ⟨i, j, H⟩
      simp [contractionCovarianceProduct]

private theorem orderedCoefficient_emptyBand_zero_of_two_vertices {r q f : ℕ}
    (hvertices : 2 ≤ r+q) (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M h 0 j = 0 := by
  have : Nonempty (Fin (r+q)) := ⟨⟨0, by omega⟩⟩
  rw [referenceUV_torusOrderedCoefficient_eq_markedTrees L hL v hv χ α M h 0 j]
  suffices hs : (∑ s ∈ Finset.univ.filter (fun s :
      {s // s ∈ referenceUV_bareSelections r q f} => referenceUV_bareRetainedWord χ s = α),
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        (referenceUV_bareSelectedCoefficient L v χ s j).occurrences.blackVertex
        (referenceUV_bareSelectedCoefficient L v χ s j).occurrences.whiteVertex,
          let A := referenceUV_bareSelectedCoefficient L v χ s j
          ((A.measure.withDensity (A.markedDensity L hL M h 0 S H)
            (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions))) = 0 by
    rw [hs, smul_zero]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro S hS
  apply Finset.sum_eq_zero
  intro H _
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  have hC (x : ReferenceUVBarePositions r q) :
      referenceUV_torusOccurrenceCovariance L hL M h 0 A.blackChirality A.whiteChirality
        (A.blackPosition x) (A.whitePosition x) = 0 := by
    ext i k
    simp [referenceUV_torusOccurrenceCovariance, referenceUV_spatialBand]
  have hc := wickSpanningTrees_card hS
  rw [Fintype.card_fin] at hc
  have hlen : 0 < S.toList.length := by rw [Finset.length_toList]; omega
  have hd : A.markedDensity L hL M h 0 S H = 0 := by
    funext x
    simp [ReferenceUVSelectedCoefficient.markedDensity, hC x, referenceUV_markedDensity,
      contractionCovarianceProduct_zero_of_edges hlen H]
  change ((A.measure.withDensity (A.markedDensity L hL M h 0 S H)
    (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions)) = _
  rw [hd, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]

/-- At the bare endpoint there are no mixed connected terms involving
two or more interaction and source insertions. -/
theorem referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices {r q f : ℕ}
    (hvertices : 2 ≤ r+q) (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h 0 j = 0 := by
  simp [referenceUV_torusCoefficient, referenceUV_symmetrizeCoefficient,
    orderedCoefficient_emptyBand_zero_of_two_vertices hvertices L hL v hv]

private theorem orderedCoefficient_emptyBand_zero_of_singleVertex_degree_lt {r q f : ℕ}
    (hvertices : r+q = 1) (hf : f < 4*r+2*q) (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M h 0 j = 0 := by
  have : Nonempty (Fin (r+q)) := ⟨⟨0, by omega⟩⟩
  rw [referenceUV_torusOrderedCoefficient_eq_markedTrees L hL v hv χ α M h 0 j]
  suffices hs : (∑ s ∈ Finset.univ.filter (fun s :
      {s // s ∈ referenceUV_bareSelections r q f} => referenceUV_bareRetainedWord χ s = α),
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        (referenceUV_bareSelectedCoefficient L v χ s j).occurrences.blackVertex
        (referenceUV_bareSelectedCoefficient L v χ s j).occurrences.whiteVertex,
          let A := referenceUV_bareSelectedCoefficient L v χ s j
          ((A.measure.withDensity (A.markedDensity L hL M h 0 S H)
            (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions))) = 0 by
    rw [hs, smul_zero]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro S hS
  apply Finset.sum_eq_zero
  intro H _
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  have hC (x : ReferenceUVBarePositions r q) :
      referenceUV_torusOccurrenceCovariance L hL M h 0 A.blackChirality A.whiteChirality
        (A.blackPosition x) (A.whitePosition x) = 0 := by
    ext i k
    simp [referenceUV_torusOccurrenceCovariance, referenceUV_spatialBand]
  have hc := wickSpanningTrees_card hS
  rw [Fintype.card_fin] at hc
  have hlen : S.toList.length = 0 := by rw [Finset.length_toList]; omega
  have hcount := referenceUV_bareSelectedCoefficient_count L v χ s j
  have hm : 0 < A.contractedPairs - S.toList.length := by
    change 2*A.contractedPairs + f = 4*r+2*q at hcount
    omega
  haveI : Nonempty (Fin (A.contractedPairs - S.toList.length)) := ⟨⟨0, hm⟩⟩
  have hres (t : S → ℝ) :
      wickResidualMatrix S A.occurrences.blackVertex A.occurrences.whiteVertex
        (0 : Matrix (Fin A.contractedPairs) (Fin A.contractedPairs) ℂ) t H = 0 := by
    ext i k
    simp [wickResidualMatrix]
  have hd : A.markedDensity L hL M h 0 S H = 0 := by
    funext x
    change referenceUV_markedDensity _ _ _ _ (referenceUV_torusOccurrenceCovariance L hL M h 0
      A.blackChirality A.whiteChirality (A.blackPosition x) (A.whitePosition x)) _ S H = _
    rw [hC x]
    simp [referenceUV_markedDensity, hres, Matrix.det_zero]
  change ((A.measure.withDensity (A.markedDensity L hL M h 0 S H)
    (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions)) = _
  rw [hd, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]

/-- At a single bare vertex, a smaller exterior degree would require
a contraction. Those degrees vanish at the empty band. -/
theorem referenceUV_torusCoefficient_emptyBand_zero_of_singleVertex_degree_lt {r q f : ℕ}
    (hvertices : r+q = 1) (hf : f < 4*r+2*q) (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h 0 j = 0 := by
  simp [referenceUV_torusCoefficient, referenceUV_symmetrizeCoefficient,
    orderedCoefficient_emptyBand_zero_of_singleVertex_degree_lt hvertices hf L hL v hv]

/-- At the bare endpoint all irrelevant fermion sectors vanish. -/
theorem referenceUV_torusCoefficient_emptyBand_zero_of_irrelevant
    {r q f : ℕ} (hf₂ : 2 ≤ f)
    (h40 : (f,q) ≠ (4,0)) (h21 : (f,q) ≠ (2,1))
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h 0 j = 0 := by
  by_cases hm : 2 ≤ r+q
  · exact referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices hm L hL v hv χ α M h j
  by_cases hu : r+q = 1
  · by_cases hf : f < 4*r+2*q
    · exact referenceUV_torusCoefficient_emptyBand_zero_of_singleVertex_degree_lt hu hf L hL v hv χ α M h j
    by_cases hgt : 4*r+2*q < f
    · exact referenceUV_torusCoefficient_eq_zero_of_bareDegree_lt hgt L hL v χ α M h 0 j
    have h : (r = 1 ∧ q = 0 ∧ f = 4) ∨ (r = 0 ∧ q = 1 ∧ f = 2) := by omega
    rcases h with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact (h40 rfl).elim
    · exact (h21 rfl).elim
  have hr : r = 0 := by omega
  have hq : q = 0 := by omega
  subst r q
  exact referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources L hL v χ α M h 0 j

end TiltedIsing.Impl.RG
