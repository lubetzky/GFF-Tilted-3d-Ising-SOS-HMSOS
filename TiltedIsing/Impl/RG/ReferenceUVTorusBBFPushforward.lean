-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
public import TiltedIsing.Impl.RG.ReferenceUVPositionWick
public import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality
import Mathlib.Tactic

/-! # The normalized torus log in occurrence coordinates

Pull the actual normalized band back to the
integrated position occurrences before pushing the log coefficient
forward. Retained probe values are unchanged by the pullback.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann MvPowerSeries

/-- The signed black–white covariance of a pair of torus position
occurrences, with the chirality selection of the reference band. -/
@[expose] noncomputable def referenceUV_torusOccurrenceCovariance
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) {q : ℕ}
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j =>
    if χ i = χ' j then -referenceUV_spatialBand L hL M h n (χ i) (x i - y j) else 0

/-- Pulling the common-carrier Fourier covariance back along independent
black and white position probes gives the signed spatial covariance. -/
theorem referenceUV_torusOccurrenceCovariance_eq_pullback
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) {q : ℕ}
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    referenceUV_torusOccurrenceCovariance L hL M h n χ χ' x y =
      Matrix.of (fun i j => ∑ a, ∑ b,
        referenceUV_positionProbe L hL M (χ i) (x i) a *
          (-referenceUV_bandCovariance L hL h (h + (n : ℤ)) M) a b *
          referenceUV_positionProbe L hL M (χ' j) (-y j) b) := by
  classical
  ext i j
  simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply]
  split_ifs with heq
  · rw [← heq]
    simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
    exact (congrArg Neg.neg (referenceUV_positionProbe_contract L hL M h n (χ i) (x i) (y j))).symm
  · symm
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hab : a = b
    · subst b
      by_cases ha : (referenceDensityTorusDecode L hL M a).1 = χ i
      · have hb : (referenceDensityTorusDecode L hL M a).1 ≠ χ' j := ha ▸ heq
        simp [referenceUV_positionProbe, hb]
      · simp [referenceUV_positionProbe, ha]
    · simp [referenceUV_bandCovariance, Matrix.diagonal_apply_ne _ hab]

/-- The log density formed with the normalized torus band and arbitrary
retained probes pushes forward to the BBF measures with the spatial
torus covariance. The base measure and projection can include collision
diagonals. The occurrence family specifies the retained and contracted
legs of one term of the expansion of the bare density words. -/
theorem referenceUV_torusProbeLog_pushforward_eq_markedTrees
    {X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype V] [LinearOrder V] [Nonempty V] {q d t : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (a : GaussianOccurrenceFamily V (q + q + t))
    (χ χ' : Fin q → Bool) (x y : X → Fin q → ℝ × ℝ)
    (e : X → Fin t → GeneratorSpace d) (u : Finset (Fin (2 * d)))
    (heven : ∀ i, Even (a.words i).length)
    (μ : VectorMeasure X ℂ) (π : X → Y) (hπ : Measurable π)
    (hD : ∀ S ∈ wickSpanningTrees (V := V),
      ∀ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        μ.Integrable (fun p => referenceUV_markedDensity a id id (e p)
          (referenceUV_torusOccurrenceCovariance L hL M h n χ χ' (x p) (y p)) u S H)) :
    let C := -referenceUV_bandCovariance L hL h (h + (n : ℤ)) M
    let K := fun p => referenceUV_torusOccurrenceCovariance L hL M h n χ χ' (x p) (y p)
    let g := fun p => (firstStepGaussianLinearGeneratorMap
      (fun i => referenceUV_positionProbe L hL M (χ i) (x p i))
      (fun j => referenceUV_positionProbe L hL M (χ' j) (-y p j))).prodMap
        (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let D := fun p => (monomialBasis d).coord u
      ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
        (referenceUV_finiteLog (Fintype.card V)
          (referenceUV_gaussianPartitionSeries C
            (a.insertion (g p ∘ gaussianPhysicalSourceVectors id id (e p)))
            (a.insertion_parityMap _ heven) - 1)) : Algebra.even d) : Algebra d)
    (μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map π =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          (μ.withDensity (fun p => referenceUV_markedDensity a id id (e p) (K p) u S H)
            (ContinuousLinearMap.mul ℝ ℂ)).map π := by
  dsimp only
  refine (?_ : _ = _).trans
    (referenceUV_gaussianLog_pushforward_eq_markedTrees a id id e
      (fun p => referenceUV_torusOccurrenceCovariance L hL M h n χ χ' (x p) (y p))
      u heven μ π hπ hD)
  congr 1
  congr 1
  funext p
  rw [referenceUV_linearProbeLog_eq_markedTree _ _ _ _ _ _ _ heven,
    referenceUV_gaussianPartitionSeries_log_eq_markedTree _ _ _ _ _ heven,
    referenceUV_torusOccurrenceCovariance_eq_pullback]

end TiltedIsing.Impl.RG
