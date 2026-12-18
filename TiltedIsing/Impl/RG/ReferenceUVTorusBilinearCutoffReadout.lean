-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearMassProjection
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import Mathlib.Tactic

/-! # The mixed UV readout on a common Fourier carrier -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Enlarging the ambient carrier does not change the mixed source
coefficient on a fixed integrated band. -/
theorem referenceUV_torusBilinearCoefficient_eq_of_ambient
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (M M' : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (hM' : h + (n : ℤ) ≤ M') (j : Fin f ⊕ Fin q) :
      referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M' h n j := by
  have hband (ω : Bool) (x : ℝ × ℝ) :
      referenceUV_spatialBand L hL M h n ω x =
      referenceUV_spatialBand L hL M' h n ω x := by
    unfold referenceUV_spatialBand
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [referenceTorus_finiteShell_eq_reflected_image L hL M _ (by omega) ω,
      referenceTorus_finiteShell_eq_reflected_image L hL M' _ (by omega) ω]
  have hCov {p : ℕ} (c d : Fin p → Bool) (x y : Fin p → ℝ × ℝ) :
      referenceUV_torusOccurrenceCovariance L hL M h n c d x y =
      referenceUV_torusOccurrenceCovariance L hL M' h n c d x y := by
    ext i k
    simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply, hband]
  have hLog
      (a : ReferenceUVSelectedCoefficient (ReferenceUVBarePositions r q)
        (ℝ × ℝ) (Fin f ⊕ Fin q) (Fin (r+q))) :
      a.logDensity L hL M h n = a.logDensity L hL M' h n := by
    funext x
    unfold ReferenceUVSelectedCoefficient.logDensity
    rw [hCov]
  simp only [referenceUV_torusBilinearCoefficient, referenceUV_symmetrizeBilinearCoefficient,
    referenceUV_torusOrderedBilinearCoefficient, referenceUV_anchoredCoefficient,
    ReferenceUVSelectedCoefficient.anchoredLog, hLog]

private theorem bilinearOrdered_emptyBand_zero_of_two_vertices {r q f : ℕ}
    (hvertices : 2 ≤ r+q) (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusOrderedBilinearCoefficient (r := r) L hL v χ α M h 0 j = 0 := by
  have : Nonempty (Fin (r+q)) := ⟨⟨0, by omega⟩⟩
  rw [referenceUV_torusOrderedBilinearCoefficient_eq_markedTrees L hL v hv χ α M h 0 j]
  suffices hs : (∑ s ∈ Finset.univ.filter (fun s :
      {s // s ∈ referenceUV_bareSelections r q f} => referenceUV_bilinearRetainedWord χ s = α),
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        (referenceUV_bilinearSelectedCoefficient L v χ s j).occurrences.blackVertex
        (referenceUV_bilinearSelectedCoefficient L v χ s j).occurrences.whiteVertex,
          let A := referenceUV_bilinearSelectedCoefficient L v χ s j
          ((A.measure.withDensity (A.markedDensity L hL M h 0 S H)
            (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions))) = 0 by
    rw [hs, smul_zero]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro S hS
  apply Finset.sum_eq_zero
  intro H _
  let A := referenceUV_bilinearSelectedCoefficient L v χ s j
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
theorem referenceUV_torusBilinearCoefficient_emptyBand_zero_of_two_vertices {r q f : ℕ}
    (hvertices : 2 ≤ r+q) (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h 0 j = 0 := by
  simp [referenceUV_torusBilinearCoefficient, referenceUV_symmetrizeBilinearCoefficient,
    bilinearOrdered_emptyBand_zero_of_two_vertices hvertices L hL v hv]

/-- A fixed-volume difference of actual mass probe readouts at two
cutoffs is controlled by the difference on the larger common carrier. -/
theorem referenceUV_bilinearPinnedWordPairings_cutoffDiff_enorm_le
    {r : ℕ} (L : ℝ) (hL : 0 < L) (N p : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities 1) (ω ω' : Bool) (k : ℤ × ℤ) :
    let P := fun M => referenceUV_bilinearPinnedWordPairings (r := r) L hL M 0 M v χ 0 ω ω' k
    let W := fun j => referenceUV_torusBilinearCoefficient (r := r) L hL v χ
      ![(ω,true),(ω',false)] (N+p) 0 j (.inr 0)
    ‖(r.factorial : ℂ)⁻¹ * (P (N+p) - P N)‖ₑ ≤ 2 * (W (N+p) - W N).variation univ := by
  intro P W
  have H := referenceUV_bilinearPinnedWordPairings_sub_enorm_le (r := r)
    L hL (N+p) N 0 (N+p) N v χ ω ω' k
  dsimp only at H
  rw [referenceUV_torusBilinearCoefficient_eq_of_ambient (r := r)
    L hL v χ ![(ω,true),(ω',false)] N (N+p) 0 N (by simp) (by push_cast; omega) (.inr 0)] at H
  exact H

/-- At positive coupling order the empty-band mixed readout vanishes.
Thus a bound for differences from the empty band also bounds the
absolute finite-volume readout, with the same variation constant. -/
theorem referenceUV_bilinearPinnedWordPairings_enorm_le_of_positive_order
    {r : ℕ} (hr : 0 < r) (L : ℝ) (hL : 0 < L) (N : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : ReferenceUVBilinearChiralities 1) (ω ω' : Bool) (k : ℤ × ℤ) :
    let W := referenceUV_torusBilinearCoefficient (r := r) L hL v χ
      ![(ω,true),(ω',false)] N 0 N (.inr 0)
    ‖(r.factorial : ℂ)⁻¹ * referenceUV_bilinearPinnedWordPairings (r := r)
      L hL N 0 N v χ 0 ω ω' k‖ₑ ≤ 2 * W.variation univ := by
  intro W
  have hEmpty (M : ℕ) : referenceUV_torusBilinearCoefficient (r := r) L hL v χ
      ![(ω,true),(ω',false)] M 0 0 (.inr 0) = 0 :=
    referenceUV_torusBilinearCoefficient_emptyBand_zero_of_two_vertices (by omega)
      L hL v hv χ _ M 0 _
  have hRead : (r.factorial : ℂ)⁻¹ *
      referenceUV_bilinearPinnedWordPairings (r := r) L hL 0 0 0 v χ 0 ω ω' k = 0 := by
    rw [referenceUV_bilinearPinnedWordPairings_eq_projected, hEmpty, VectorMeasure.integral_zero_vectorMeasure, mul_zero]
  have H := referenceUV_bilinearPinnedWordPairings_cutoffDiff_enorm_le (r := r)
    L hL 0 N v χ ω ω' k
  dsimp only at H
  rw [zero_add, mul_sub, hRead, sub_zero, hEmpty, sub_zero] at H
  exact H

end TiltedIsing.Impl.RG
