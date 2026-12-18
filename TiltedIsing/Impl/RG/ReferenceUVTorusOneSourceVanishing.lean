-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredWedgePairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import Mathlib.Tactic

/-! # Vanishing of the scalar one-source coefficient

Reflection preserves the pinned position law and the
even potential. In the scalar one-source sector every bare
contribution has an odd number of Wick pairs.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem spatialBand_neg (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (ω : Bool) (x : ℝ × ℝ) :
    referenceUV_spatialBand L hL M h n ω (-x) = -referenceUV_spatialBand L hL M h n ω x := by
  unfold referenceUV_spatialBand
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hs : h + 1 + (i : ℤ) ≤ M := by
    have hi' := Finset.mem_range.mp hi
    omega
  rw [referenceTorus_finiteShell_eq_image L hL M _ hs ω (-x),
    referenceTorus_finiteShell_eq_image L hL M _ hs ω x,
    referenceDensityTorusShellImageKernel_eq_neg_unreflected L hL _ ω x]
  simp [referenceDensityTorusShellImageKernel]

private theorem contractionCovarianceProduct_neg {m p : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (H : ContractionHistory m p) :
    contractionCovarianceProduct (-C) H = (-1 : ℂ)^p * contractionCovarianceProduct C H := by
  induction p generalizing m with
  | zero => simp [contractionCovarianceProduct]
  | succ p ih =>
    cases m with
    | zero => exact nomatch H
    | succ m =>
      rcases H with ⟨i, j, H⟩
      change (-C) i j * contractionCovarianceProduct ((-C).submatrix i.succAbove j.succAbove) H = _
      have hsub : (-C).submatrix i.succAbove j.succAbove = -(C.submatrix i.succAbove j.succAbove) := by
        ext a b
        rfl
      rw [hsub, ih (C.submatrix i.succAbove j.succAbove) H]
      simp only [contractionCovarianceProduct, Matrix.neg_apply, pow_succ]
      ring

private theorem markedDensity_neg_covariance
    {V : Type*} [Fintype V] [LinearOrder V] {m d t : ℕ}
    (A : GaussianOccurrenceFamily V (m+m+t)) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin m) (Fin m) ℂ) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory m S.toList.length) :
    referenceUV_markedDensity A id id e (-C) u S H =
      (-1 : ℂ)^m * referenceUV_markedDensity A id id e C u S H := by
  have hres (x : S → ℝ) : wickResidualMatrix S A.blackVertex A.whiteVertex (-C) x H =
      (-1 : ℂ) • wickResidualMatrix S A.blackVertex A.whiteVertex C x H := by
    ext i j
    simp only [wickResidualMatrix, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdet (x : S → ℝ) : (wickResidualMatrix S A.blackVertex A.whiteVertex (-C) x H).det =
      (-1 : ℂ)^(m - S.toList.length) * (wickResidualMatrix S A.blackVertex A.whiteVertex C x H).det := by
    rw [hres, Matrix.det_smul, Fintype.card_fin]
  have hpow : (-1 : ℂ)^m = (-1 : ℂ)^S.toList.length * (-1 : ℂ)^(m - S.toList.length) := by
    rw [← pow_add, Nat.add_sub_of_le (contractionHistory_le H)]
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul,
    contractionCovarianceProduct_neg, hdet, integral_const_mul, hpow]
  ring

private theorem bareSelectedMarkedDensity_oneSource_neg
    {r : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin 1 → Bool) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (s : {s // s ∈ referenceUV_bareSelections r 1 0}) (j : Fin 0 ⊕ Fin 1)
    (S : Finset (ForestPair (Fin (r+1))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) (x : ReferenceUVBarePositions r 1) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    A.markedDensity L hL M h n S H (-x) = -A.markedDensity L hL M h n S H x := by
  intro A
  let C := fun x => referenceUV_torusOccurrenceCovariance L hL M h n A.blackChirality
    A.whiteChirality (A.blackPosition x) (A.whitePosition x)
  have hc : C (-x) = -C x := by
    ext i j
    have hb : A.blackPosition (-x) i = -A.blackPosition x i := rfl
    have hw : A.whitePosition (-x) j = -A.whitePosition x j := rfl
    simp only [C, referenceUV_torusOccurrenceCovariance, Matrix.of_apply, Matrix.neg_apply, hb, hw]
    split_ifs
    · have hd : -A.blackPosition x i - -A.whitePosition x j =
          -(A.blackPosition x i - A.whitePosition x j) := by abel
      rw [hd, spatialBand_neg L hL M h n hM]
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

private theorem bareHaarOnLift_measurePreserving_neg {n : ℕ} (L : ℝ) (a : Fin n) :
    MeasurePreserving (fun x : Fin n → ℝ × ℝ => -x)
      (referenceUV_bareHaarOnLift L a) (referenceUV_bareHaarOnLift L a) := by
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let m : Fin n → Measure (ℝ × ℝ) := fun i => if i = a then Measure.dirac 0 else volume.restrict B
  have hpre : (fun x : ℝ × ℝ => -x) ⁻¹' B = B := by
    ext x
    simp [B, dist_zero_right]
  have hb : MeasurePreserving (fun x : ℝ × ℝ => -x) (volume.restrict B) (volume.restrict B) := by
    have hp := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).restrict_preimage
      (measurableSet_closedBall : MeasurableSet B)
    change MeasurePreserving (fun x : ℝ × ℝ => -x) (volume.restrict
      ((fun x : ℝ × ℝ => -x) ⁻¹' B)) (volume.restrict B) at hp
    rwa [hpre] at hp
  have (i : Fin n) : IsFiniteMeasure (m i) := by
    dsimp [m]
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have ht (i : Fin n) : MeasurePreserving (fun x : ℝ × ℝ => -x) (m i) (m i) := by
    dsimp [m]
    split_ifs
    · exact ⟨measurable_neg, by simpa using
        (Measure.map_dirac' (measurable_neg : Measurable (fun x : ℝ × ℝ => -x))
          (0 : ℝ × ℝ))⟩
    · exact hb
  exact measurePreserving_pi m m ht

private theorem barePinnedMeasure_map_neg {r q : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hvEven : ∀ x, v (-x) = v x)
    (a : Fin (2*r+q)) :
    (referenceUV_barePinnedMeasure L v a).map Neg.neg = referenceUV_barePinnedMeasure L v a := by
  letI : Fact (0 < L) := ⟨hL⟩
  let m := referenceUV_bareHaarOnLift L a
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let e : ReferenceUVBarePositions r q → ReferenceUVBarePositions r q := Neg.neg
  have he := bareHaarOnLift_measurePreserving_neg L a
  let m₀ (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
    if i = a then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
  have (i : Fin (2*r+q)) : IsFiniteMeasure (m₀ i) := by
    dsimp [m₀]
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  let : IsFiniteMeasure m := inferInstanceAs (IsFiniteMeasure (Measure.pi m₀))
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hP : Measurable P := by
    apply Continuous.measurable
    unfold P referenceUV_barePotentialDensity
    apply continuous_finsetProd
    intro k _
    apply hv.comp
    apply (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L).comp continuous_snd)).comp
    exact (continuous_apply _).sub (continuous_apply _)
  have hPi : Integrable P m := by
    apply Integrable.of_bound hP.aestronglyMeasurable (|K|^r)
    filter_upwards with x
    rw [show |K|^r = ∏ _ : Fin r, |K| by simp]
    unfold P referenceUV_barePotentialDensity
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ =>
      (hK _ (Set.mem_univ _)).trans (le_abs_self _)
  have hneg (x : ReferenceUVBarePositions r q) : P (e x) = P x := by
    unfold P referenceUV_barePotentialDensity
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show (e x) (referenceUV_barePair k 0) - (e x) (referenceUV_barePair k 1) =
      -(x (referenceUV_barePair k 0) - x (referenceUV_barePair k 1)) by
        change (-x (referenceUV_barePair k 0)) - (-x (referenceUV_barePair k 1)) = _
        abel]
    simpa only [referenceUV_toSquareTorus, Prod.fst_neg, Prod.snd_neg, AddCircle.coe_neg,
      Prod.neg_mk] using hvEven (referenceUV_toSquareTorus L
        (x (referenceUV_barePair k 0) - x (referenceUV_barePair k 1)))
  change (m.withDensityᵥ P).map e = m.withDensityᵥ P
  ext s hs
  rw [VectorMeasure.map_apply _ he.measurable hs, withDensityᵥ_apply hPi (he.measurable hs),
    withDensityᵥ_apply hPi hs]
  have hh := (he.restrict_preimage hs).integral_comp
    (measurableEmbedding_neg : MeasurableEmbedding e) P
  change (∫ x in e ⁻¹' s, P (e x) ∂m) = _ at hh
  simpa only [hneg] using hh

private theorem bareMarkedPushforward_oneSource_zero
    {r : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hvEven : ∀ x, v (-x) = v x)
    (χ : Fin 1 → Bool) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (s : {s // s ∈ referenceUV_bareSelections r 1 0}) (j : Fin 0 ⊕ Fin 1)
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    ((A.measure.withDensity (A.markedDensity L hL M h n S H)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions)) = 0 := by
  intro A
  let μ := A.measure
  let D := A.markedDensity L hL M h n S H
  let keep := referenceUV_reanchor j ∘ A.positions
  let e : ReferenceUVBarePositions r 1 → ReferenceUVBarePositions r 1 := Neg.neg
  have hD : μ.Integrable D :=
    referenceUV_bareSelectedCoefficient_marked_integrable L hL v hv χ s j M h n S hS H
  have hμ : μ.map e = μ := barePinnedMeasure_map_neg L hL v hv hvEven _
  have hodd (x : ReferenceUVBarePositions r 1) : D (e x) = -D x :=
    bareSelectedMarkedDensity_oneSource_neg L hL v χ M h n hM s j S H x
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
theorem referenceUV_torusCoefficient_oneSourceScalar_eq_zero
    {r : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hvEven : ∀ x, v (-x) = v x)
    (χ : Fin 1 → Bool) (α : Fin 0 → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M) (j : Fin 0 ⊕ Fin 1) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j = 0 := by
  have : Nonempty (Fin (r+1)) := ⟨⟨0, by omega⟩⟩
  rw [referenceUV_torusCoefficient_eq_markedTrees L hL v hv χ α M h n j]
  unfold referenceUV_symmetrizeCoefficient
  have hz (χ' : Fin 1 → Bool) (α' : Fin 0 → Bool × Bool) (j' : Fin 0 ⊕ Fin 1) :
      (∑ i ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r 1 0} =>
        referenceUV_bareRetainedWord χ' s = α'),
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          (referenceUV_bareSelectedCoefficient L v χ' i j').occurrences.blackVertex
          (referenceUV_bareSelectedCoefficient L v χ' i j').occurrences.whiteVertex,
          let A := referenceUV_bareSelectedCoefficient L v χ' i j'
          ((A.measure.withDensity (A.markedDensity L hL M h n S H)
            (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j' ∘ A.positions))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun S hS =>
      Finset.sum_eq_zero fun H _ => ?_
    exact bareMarkedPushforward_oneSource_zero L hL v hv hvEven χ' M h n hM i j' S hS H
  simp only [hz, smul_zero, VectorMeasure.map_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG
