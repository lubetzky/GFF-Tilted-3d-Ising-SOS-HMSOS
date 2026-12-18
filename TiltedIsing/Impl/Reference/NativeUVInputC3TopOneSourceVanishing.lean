-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBubble
import all TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceVanishing
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import Mathlib.Tactic

/-! # Reflection cancellation of the transported one-source scalar -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topSpatialBand_neg (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation)
    (h : ℤ) (M : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopSpatialBand L hL top h M ω (-x) =
      -nativeUVC3TopSpatialBand L hL top h M ω x := by
  have h₀ := nativeUVC3TopSpatialBand_quarterTurn L hL top h M ω x
  have h₁ := nativeUVC3TopSpatialBand_quarterTurn L hL top h M ω (x.2,-x.1)
  have he : (-x.1,-x.2) = -x := rfl
  rw [he] at h₁
  rw [h₁, ← mul_assoc] at h₀
  have hi : -(if ω then Complex.I else -Complex.I) * -(if ω then Complex.I else -Complex.I) =
      (-1 : ℂ) := by cases ω <;> simp [Complex.I_mul_I]
  rw [hi, neg_one_mul] at h₀
  exact (neg_eq_iff_eq_neg.mp h₀.symm)

private theorem topBareSelectedMarkedDensity_oneSource_neg
    {r : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin 1 → Bool) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r 1 0}) (j : Fin 0 ⊕ Fin 1)
    (S : Finset (ForestPair (Fin (r+1))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) (x : ReferenceUVBarePositions r 1) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H (-x) = -nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x := by
  intro A
  let C := fun x => nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality
    A.whiteChirality (A.blackPosition x) (A.whitePosition x)
  have hc : C (-x) = -C x := by
    ext i j
    have hb : A.blackPosition (-x) i = -A.blackPosition x i := rfl
    have hw : A.whitePosition (-x) j = -A.whitePosition x j := rfl
    simp only [C, nativeUVC3TopOccurrenceCovariance, Matrix.of_apply, Matrix.neg_apply, hb, hw]
    split_ifs
    · have hd : -A.blackPosition x i - -A.whitePosition x j =
          -(A.blackPosition x i - A.whitePosition x j) := by abel
      rw [hd, topSpatialBand_neg L hL top h M]
    · exact neg_zero.symm
  have hcount : A.contractedPairs = 2*r+1 := by
    have h := referenceUV_bareSelectedCoefficient_count L v χ s j
    change 2*A.contractedPairs + 0 = 4*r+2*1 at h
    omega
  have hs : (-1 : ℂ)^A.contractedPairs = -1 := by
    rw [hcount, pow_add, pow_mul]
    norm_num
  change referenceUV_markedDensity A.occurrences id id (A.retainedProbes (-x)) (C (-x))
      A.monomial S H =
    -referenceUV_markedDensity A.occurrences id id (A.retainedProbes x) (C x) A.monomial S H
  rw [hc, show A.retainedProbes (-x) = A.retainedProbes x from rfl,
    markedDensity_neg_covariance, hs, neg_one_mul]

private theorem topBareMarkedPushforward_oneSource_zero
    {r : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hvEven : ∀ x, v (-x) = v x)
    (χ : Fin 1 → Bool) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r 1 0}) (j : Fin 0 ⊕ Fin 1)
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    ((A.measure.withDensity (nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions)) = 0 := by
  intro A
  let μ := A.measure
  let D := nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H
  let keep := referenceUV_reanchor j ∘ A.positions
  let e : ReferenceUVBarePositions r 1 → ReferenceUVBarePositions r 1 := Neg.neg
  have hD : μ.Integrable D :=
    nativeUVC3TopSelectedMarkedDensity_integrable L hL v hv χ s j top h M S hS H
  have hμ : μ.map e = μ := barePinnedMeasure_map_neg L hL v hv hvEven _
  have hodd (x : ReferenceUVBarePositions r 1) : D (e x) = -D x :=
    topBareSelectedMarkedDensity_oneSource_neg L hL v χ top h M s j S H x
  have hzero : (∫ᵛ x, D x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = 0 := by
    have hx := (measurableEmbedding_neg : MeasurableEmbedding e).integral_map_vectorMeasure
      (μ := μ) (B := ContinuousLinearMap.mul ℝ ℂ) (f := D)
    rw [hμ] at hx
    have hh : (fun x => D (e x)) = fun x => -D x := funext hodd
    rw [hh, VectorMeasure.integral_fun_neg] at hx
    exact neg_eq_self.mp hx.symm
  have hk (x : ReferenceUVBarePositions r 1) : keep x = 0 := by
    funext i
    change A.positions x i - A.positions x j = 0
    rw [Subsingleton.elim i j, sub_self]
  have hkeep : Measurable keep := by
    rw [funext hk]
    exact measurable_const
  ext B hB
  rw [VectorMeasure.map_apply _ hkeep hB, VectorMeasure.withDensity_apply hD,
    zero_apply]
  by_cases hb : (0 : (Fin 0 ⊕ Fin 1) → ℝ × ℝ) ∈ B
  · have he' : keep ⁻¹' B = Set.univ := by ext x; simp [hk, hb]
    rw [he', VectorMeasure.restrict_univ]
    exact hzero
  · have he' : keep ⁻¹' B = ∅ := by ext x; simp [hk, hb]
    simp [he']

/-- The scalar one-source kernel of each cutoff family vanishes:
reflection makes each connected marked contribution odd. -/
theorem nativeUVC3TopOrderedCoefficient_oneSourceScalar_eq_zero
    {r : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hvEven : ∀ x, v (-x) = v x)
    (χ : Fin 1 → Bool) (α : Fin 0 → Bool × Bool)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (j : Fin 0 ⊕ Fin 1) :
    nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M χ α j = 0 := by
  have : Nonempty (Fin (r+1)) := ⟨⟨0, by omega⟩⟩
  rw [nativeUVC3TopOrderedCoefficient_eq_markedTrees L hL v hv top h M χ α j]
  have hz (χ' : Fin 1 → Bool) (α' : Fin 0 → Bool × Bool) (j' : Fin 0 ⊕ Fin 1) :
      (∑ i ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r 1 0} =>
        referenceUV_bareRetainedWord χ' s = α'),
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          (referenceUV_bareSelectedCoefficient L v χ' i j').occurrences.blackVertex
          (referenceUV_bareSelectedCoefficient L v χ' i j').occurrences.whiteVertex,
          let A := referenceUV_bareSelectedCoefficient L v χ' i j'
          ((A.measure.withDensity (nativeUVC3TopBareMarkedDensity L hL v χ' i j' top h M S H)
            (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j' ∘ A.positions))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun S hS =>
      Finset.sum_eq_zero fun H _ => ?_
    exact topBareMarkedPushforward_oneSource_zero L hL v hv hvEven χ' top h M i j' S hS H
  rw [hz, smul_zero]

/-- The single-source scalar of the actual compact-width regulator
vanishes order by order, before taking any cutoff limit. -/
theorem nativeUVC3TopCoefficient_oneSourceScalar_eq_zero
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) (hside : 1 ≤ L)
    (top : NativeUVC3TopDilation) (h M r : ℕ)
    (χ : Fin 1 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 1) :
    nativeUVC3TopCoefficient L w hL hw top h M r χ α j = 0 := by
  obtain ⟨_,_,_,_,_,_,H⟩ := nativeUVTorusPotential_uniformBounds w 0 hw le_rfl
  have hv := H L hL hside
  unfold nativeUVC3TopCoefficient referenceUV_symmetrizeCoefficient
  simp only [nativeUVC3TopOrderedCoefficient_oneSourceScalar_eq_zero L hL
    (nativeUVTorusPotential L w hL hw) hv.continuous hv.even,
    VectorMeasure.map_zero, smul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.Reference
