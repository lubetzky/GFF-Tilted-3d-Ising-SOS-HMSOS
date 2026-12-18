-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVGaussianPartitionSeries
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Tactic

/-! # Pushforward of the exact finite-probe logarithmic coefficients

A finite complex position measure can carry collisions. Expanding the
logarithmic density before projecting to relative coordinates gives
one signed pushforward per marked BBF term.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann MvPowerSeries

/-- Density of one marked BBF term, including the two Wick/cofactor
signs, all tree covariances and the residual determinant integral. -/
@[expose] noncomputable def referenceUV_markedDensity
    {V : Type*} [Fintype V] [LinearOrder V] {m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin m) (Fin m) ℂ) (u : Finset (Fin (2 * d)))
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length) : ℂ :=
  (monomialBasis d).coord u
    (((a.wickSign * (contractionHistorySign h : ℂ)) *
      contractionCovarianceProduct (C.submatrix b w) h *
        ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S a.blackVertex a.whiteVertex (C.submatrix b w) s h).det) •
      ExteriorAlgebra.ιMulti ℂ t e)

/-- Weighted pushforward distributes over a finite connected expansion.
The equality holds as vector measures on the full target sigma algebra. -/
theorem referenceUV_pushforward_sum_density
    {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (π : X → Y) (hπ : Measurable π)
    (s : Finset I) (D : I → X → ℂ) (hD : ∀ i ∈ s, μ.Integrable (D i)) :
    (μ.withDensity (fun x => ∑ i ∈ s, D i x) (ContinuousLinearMap.mul ℝ ℂ)).map π =
      ∑ i ∈ s, (μ.withDensity (D i) (ContinuousLinearMap.mul ℝ ℂ)).map π := by
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.map_apply _ hπ hA, VectorMeasure.withDensity_apply]
  · rw [VectorMeasure.integral_finsetSum]
    · let eval : VectorMeasure Y ℂ →+ ℂ :=
        { toFun := fun ν => ν A, map_zero' := rfl, map_add' := fun _ _ => rfl }
      rw [show (∑ i ∈ s, (μ.withDensity (D i) (ContinuousLinearMap.mul ℝ ℂ)).map π) A =
          eval (∑ i ∈ s, (μ.withDensity (D i) (ContinuousLinearMap.mul ℝ ℂ)).map π) from rfl,
        map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      change _ = ((μ.withDensity (D i) (ContinuousLinearMap.mul ℝ ℂ)).map π) A
      rw [VectorMeasure.map_apply _ hπ hA, VectorMeasure.withDensity_apply (hD i hi)]
    · exact fun i hi => (hD i hi).restrict
  · exact VectorMeasure.Integrable.fun_finsetSum s hD

/-- Integrating the exact finite-probe log density against a position
measure and pushing it forward equals the sum of signed BBF pushforwards.
The test probes can vary with position; the measure may charge collisions. -/
theorem referenceUV_gaussianLog_pushforward_eq_markedTrees
    {X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype V] [LinearOrder V] [Nonempty V] {m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : X → Fin t → GeneratorSpace d)
    (C : X → Matrix (Fin m) (Fin m) ℂ) (u : Finset (Fin (2 * d)))
    (heven : ∀ i, Even (a.words i).length)
    (μ : VectorMeasure X ℂ) (π : X → Y) (hπ : Measurable π)
    (hD : ∀ S ∈ wickSpanningTrees (V := V),
      ∀ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        μ.Integrable (fun x => referenceUV_markedDensity a b w (e x) (C x) u S h)) :
    (μ.withDensity (fun x => (monomialBasis d).coord u
      ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
        (referenceUV_finiteLog (Fintype.card V)
          (referenceUV_gaussianPartitionSeries (C x)
            (a.insertion (gaussianPhysicalSourceVectors b w (e x)))
            (a.insertion_parityMap _ heven) - 1)) : Algebra.even d) : Algebra d)) (ContinuousLinearMap.mul ℝ ℂ)).map π =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          (μ.withDensity (fun x => referenceUV_markedDensity a b w (e x) (C x) u S h)
            (ContinuousLinearMap.mul ℝ ℂ)).map π := by
  let F (S : Finset (ForestPair V)) (x : X) :=
    ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
      referenceUV_markedDensity a b w (e x) (C x) u S h
  let push (D : X → ℂ) := (μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map π
  have hfun :
      (fun x => (monomialBasis d).coord u
        ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
        (referenceUV_finiteLog (Fintype.card V)
          (referenceUV_gaussianPartitionSeries (C x)
            (a.insertion (gaussianPhysicalSourceVectors b w (e x)))
            (a.insertion_parityMap _ heven) - 1)) : Algebra.even d) : Algebra d)) =
      (fun x => ∑ S ∈ wickSpanningTrees (V := V), F S x) := by
    funext x
    change _ = gaussianMarkedTreeCoefficient a b w (e x) (C x) u
    exact referenceUV_gaussianPartitionSeries_log_eq_markedTree a b w (e x) (C x) heven u
  refine (congrArg push hfun).trans ?_
  have hF : ∀ S ∈ wickSpanningTrees (V := V), μ.Integrable (F S) := fun S hS =>
    VectorMeasure.Integrable.fun_finsetSum _ (hD S hS)
  refine (referenceUV_pushforward_sum_density μ π hπ _ F hF).trans ?_
  change ∑ S ∈ wickSpanningTrees (V := V), push (F S) = _
  refine Finset.sum_congr rfl fun S hS => ?_
  exact referenceUV_pushforward_sum_density μ π hπ _ _ (hD S hS)

end TiltedIsing.Impl.RG
