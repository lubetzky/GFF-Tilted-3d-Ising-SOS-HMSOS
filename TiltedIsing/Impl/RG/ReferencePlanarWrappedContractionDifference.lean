-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellMixedVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientProductRestore

/-! # Telescoping independently wrapped incoming coefficients -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- For a fixed torus shell density, the difference of two contractions
with signed periodized inputs and output telescopes with one difference
of the original pinned measures in each term. -/
theorem referencePlanar_wrappedTorusContraction_sub_eq_sum
    {b f q : ℕ} {f' q' : Fin b → ℕ}
    (L : ℝ) [Fact (0 < L)]
    (K J : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] [∀ i, IsFiniteMeasure (J i).variation]
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i)) (j : Fin f ⊕ Fin q)
    (D : (∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → ℂ) (hD : Continuous D)
    (keep : (∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → (Fin f ⊕ Fin q) → ℝ × ℝ) :
    let W (i k : Fin b) := if k = i then K k - J k else if k < i then K k else J k
    let P (X : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ) :=
      referenceUV_wrappedCoefficientReanchor L j
        (((referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L
          (referenceUV_wrappedCoefficientReanchor L (j₀ i) (X i)))).withDensity
            D (ContinuousLinearMap.mul ℝ ℂ)).map keep)
    P K - P J = ∑ i, P (W i) := by
  intro W P
  let A i := referenceUV_wrappedCoefficientReanchor L (j₀ i)
  have hK (i : Fin b) : IsFiniteMeasure (A i (K i)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L (j₀ i) (K i))
  have hJ (i : Fin b) : IsFiniteMeasure (A i (J i)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L (j₀ i) (J i))
  have h := referenceUV_torusRestoreWeightedPushforward_sub_eq_sum L
    (fun i => A i (K i)) (fun i => A i (J i)) D hD keep
  dsimp only at h
  have hW (i k : Fin b) : (if k = i then A k (K k) - A k (J k)
      else if k < i then A k (K k) else A k (J k)) = A k (W i k) := by
    simp only [W]
    split_ifs <;> simp only [A, map_sub]
  simp_rw [hW] at h
  have hout := congrArg (referenceUV_wrappedCoefficientReanchor L j) h
  simpa only [P, A, map_sub, map_sum] using hout

/-- The telescoped incoming difference retains the original pins
almost everywhere for its variation. -/
theorem referencePlanar_torusContraction_difference_pin
    {b : ℕ} {f q : Fin b → ℕ}
    (K J : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) ℂ)
    (j₀ : ∀ i, Fin (f i) ⊕ Fin (q i))
    (hK : ∀ i, ∀ᵐ x ∂(K i).variation, x (j₀ i) = 0)
    (hJ : ∀ i, ∀ᵐ x ∂(J i).variation, x (j₀ i) = 0) (i k : Fin b) :
    let W := if k = i then K k - J k else if k < i then K k else J k
    ∀ᵐ x ∂W.variation, x (j₀ k) = 0 := by
  dsimp only
  split_ifs with h
  · exact ae_mono VectorMeasure.variation_sub_le (ae_add_measure_iff.mpr ⟨hK k, hJ k⟩)
  · exact hK k
  · exact hJ k

/-- At the actual torus input, restoring the coefficient at its own
pin gives the unwrapped contraction used by the shell-step identity.
The resulting difference with independently wrapped planar inputs
has one pinned input defect per summand. -/
theorem referencePlanar_torusRestoredContraction_sub_wrapped_eq_sum
    {b f q : ℕ} (r' f' q' : Fin b → ℕ) [∀ i, Nonempty (Fin (r' i + q' i))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ∀ i, Fin (q' i) → Bool) (α : ∀ i, Fin (f' i) → Bool × Bool)
    (J : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (J i).variation]
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i)) (j : Fin f ⊕ Fin q)
    (hJ : ∀ i, ∀ᵐ x ∂(J i).variation, x (j₀ i) = 0)
    (D : (∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → ℂ) (hD : Continuous D)
    (keep : (∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → (Fin f ⊕ Fin q) → ℝ × ℝ) :
    let K i := referenceUV_torusCoefficient (r := r' i) L hL v (χ i) (α i) M h n (j₀ i)
    let W (i k : Fin b) := if k = i then K k - J k else if k < i then K k else J k
    let read (X : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ) :=
      referenceUV_wrappedCoefficientReanchor L j
        (((referenceUV_coefficientProduct X).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep)
    let P (X : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ) :=
      read (fun i => referenceUV_restoreCoefficient L
        (referenceUV_wrappedCoefficientReanchor L (j₀ i) (X i)))
    read (fun i => referenceUV_torusRestoredCoefficient (r := r' i)
      L hL v (χ i) (α i) M h n (j₀ i)) - P J = ∑ i, P (W i) ∧
      ∀ i k, ∀ᵐ x ∂(W i k).variation, x (j₀ k) = 0 := by
  intro K W read P
  have hK (i : Fin b) : IsFiniteMeasure (K i).variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v (χ i) (α i) M h n (j₀ i)
  have he (i : Fin b) :
      referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ i) (α i) M h n (j₀ i) =
        referenceUV_restoreCoefficient L (referenceUV_wrappedCoefficientReanchor L (j₀ i) (K i)) := by
    rw [referenceUV_torusRestoredCoefficient_eq_restoreCoefficient L hL v hv]
    exact congrArg (referenceUV_restoreCoefficient L)
      (referenceUV_torusCoefficient_wrapReanchor L hL v hv (χ i) (α i) M h n (j₀ i) (j₀ i))
  have hpin (i : Fin b) : ∀ᵐ x ∂(K i).variation, x (j₀ i) = 0 :=
    referenceUV_torusCoefficient_anchor_eq_zero_ae L hL v hv (χ i) (α i) M h n (j₀ i)
  refine ⟨?_, referencePlanar_torusContraction_difference_pin K J j₀ hpin hJ⟩
  rw [funext he]
  exact referencePlanar_wrappedTorusContraction_sub_eq_sum L K J j₀ j D hD keep

end TiltedIsing.Impl.RG
