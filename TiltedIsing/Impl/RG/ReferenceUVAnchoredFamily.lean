-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBBFPushforward
import Mathlib.Tactic

/-! # Finite sums of anchored reference coefficient measures

At fixed coupling and source order, the output of
each retained selection is a measure on the same relative-position
space. The signed sum is formed before taking variation.
-/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Put all output coordinates in the frame of the chosen surviving slot.
Keeping its zero coordinate makes changes of anchor maps on one space. -/
@[expose] def referenceUV_reanchor {G I : Type*} [Sub G] (j : I) (x : I → G) :
    I → G := fun i => x i - x j

theorem referenceUV_reanchor_measurable {G I : Type*} [MeasurableSpace G]
    [Sub G] [MeasurableSub₂ G] (j : I) :
    Measurable (referenceUV_reanchor j : (I → G) → I → G) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).sub (measurable_pi_apply j)

theorem referenceUV_reanchor_reanchor {G I : Type*} [AddCommGroup G]
    (j k : I) (x : I → G) :
    referenceUV_reanchor k (referenceUV_reanchor j x) = referenceUV_reanchor k x := by
  funext i
  simp only [referenceUV_reanchor]
  abel

/-- One contributing selection, with a separate position measure and projection.
The source slots, if any, are part of the output of `positions`. -/
structure ReferenceUVSelectedCoefficient (X G I V : Type*) [MeasurableSpace X]
    [Fintype V] [LinearOrder V] where
  contractedPairs : ℕ
  retainedSlots : ℕ
  probeSize : ℕ
  occurrences : GaussianOccurrenceFamily V (contractedPairs + contractedPairs + retainedSlots)
  evenWords : ∀ i, Even (occurrences.words i).length
  blackChirality : Fin contractedPairs → Bool
  whiteChirality : Fin contractedPairs → Bool
  blackPosition : X → Fin contractedPairs → ℝ × ℝ
  whitePosition : X → Fin contractedPairs → ℝ × ℝ
  retainedProbes : X → Fin retainedSlots → GeneratorSpace probeSize
  monomial : Finset (Fin (2 * probeSize))
  measure : VectorMeasure X ℂ
  positions : X → I → G

variable {X G I V A : Type*} [MeasurableSpace X] [MeasurableSpace G]
  [AddCommGroup G] [Fintype V] [LinearOrder V]

/-- The actual logarithmic integrand on the selected occurrence space,
using the spatial pullback of the normalized Fourier covariance. -/
@[expose] noncomputable def ReferenceUVSelectedCoefficient.logDensity
    (a : ReferenceUVSelectedCoefficient X G I V) (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (x : X) : ℂ :=
  let C := referenceUV_torusOccurrenceCovariance L hL M h n
    a.blackChirality a.whiteChirality (a.blackPosition x) (a.whitePosition x)
  (monomialBasis a.probeSize).coord a.monomial
    ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_finiteLog (Fintype.card V)
        (referenceUV_gaussianPartitionSeries C
          (a.occurrences.insertion
            (gaussianPhysicalSourceVectors id id (a.retainedProbes x)))
          (a.occurrences.insertion_parityMap _ a.evenWords) - 1)) :
        Algebra.even a.probeSize) : Algebra a.probeSize)

/-- The selected pushforward in a specified output frame. -/
@[expose] noncomputable def ReferenceUVSelectedCoefficient.anchoredLog
    (a : ReferenceUVSelectedCoefficient X G I V) (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : I) : VectorMeasure (I → G) ℂ :=
  (a.measure.withDensity (a.logDensity L hL M h n) (ContinuousLinearMap.mul ℝ ℂ)).map
    (referenceUV_reanchor j ∘ a.positions)

/-- A marked BBF integrand uses the same actual normalized band and
occurrence coordinates as the selected logarithm. -/
@[expose] noncomputable def ReferenceUVSelectedCoefficient.markedDensity
    (a : ReferenceUVSelectedCoefficient X G I V) (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (S : Finset (ForestPair V))
    (H : ContractionHistory a.contractedPairs S.toList.length) (x : X) : ℂ :=
  referenceUV_markedDensity a.occurrences id id (a.retainedProbes x)
    (referenceUV_torusOccurrenceCovariance L hL M h n a.blackChirality
      a.whiteChirality (a.blackPosition x) (a.whitePosition x)) a.monomial S H

/-- Fixed-degree coefficient after summing the selected logarithmic
pushforwards. The prefactor removes polarization of the coupling and
source labels when the selected integrands are polarized derivatives. -/
@[expose] noncomputable def referenceUV_anchoredCoefficient
    (s : Finset A) (a : A → ReferenceUVSelectedCoefficient X G I V)
    (c : ℂ) (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (j : I) :
      VectorMeasure (I → G) ℂ :=
  c • ∑ i ∈ s, (a i).anchoredLog L hL M h n j

/-- Summing the selected pushforwards gives the full finite selection sum
of signed trees, on every measurable set, including collision diagonals. -/
theorem referenceUV_anchoredCoefficient_eq_markedTrees
    [MeasurableSub₂ G] [Nonempty V]
    (s : Finset A) (a : A → ReferenceUVSelectedCoefficient X G I V)
    (c : ℂ) (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (j : I)
    (hp : ∀ i ∈ s, Measurable (a i).positions)
    (hi : ∀ i ∈ s, ∀ S ∈ wickSpanningTrees (V := V),
      ∀ H ∈ compatibleContractionHistories S.toList (a i).occurrences.blackVertex
        (a i).occurrences.whiteVertex,
        (a i).measure.Integrable ((a i).markedDensity L hL M h n S H)) :
    referenceUV_anchoredCoefficient s a c L hL M h n j =
      c • ∑ i ∈ s, ∑ S ∈ wickSpanningTrees (V := V),
        ∑ H ∈ compatibleContractionHistories S.toList (a i).occurrences.blackVertex
            (a i).occurrences.whiteVertex,
          (((a i).measure.withDensity ((a i).markedDensity L hL M h n S H)
            (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ (a i).positions)) := by
  unfold referenceUV_anchoredCoefficient
  congr 1
  apply Finset.sum_congr rfl
  intro i his
  exact referenceUV_gaussianLog_pushforward_eq_markedTrees (a i).occurrences id id
    (a i).retainedProbes
    (fun x => referenceUV_torusOccurrenceCovariance L hL M h n (a i).blackChirality
      (a i).whiteChirality ((a i).blackPosition x) ((a i).whitePosition x))
    (a i).monomial (a i).evenWords (a i).measure _
    ((referenceUV_reanchor_measurable j).comp (hp i his)) (hi i his)

/-- Re-pinning a selected coefficient only changes its output frame.
This identity holds without a density with respect to position Haar measure. -/
theorem ReferenceUVSelectedCoefficient.anchoredLog_map_reanchor
    [MeasurableSub₂ G]
    (a : ReferenceUVSelectedCoefficient X G I V) (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : I) (ha : Measurable a.positions) :
    (a.anchoredLog L hL M h n j).map (referenceUV_reanchor k) =
      a.anchoredLog L hL M h n k := by
  unfold ReferenceUVSelectedCoefficient.anchoredLog
  have hj := (referenceUV_reanchor_measurable j).comp ha
  have hk := referenceUV_reanchor_measurable (G := G) k
  apply VectorMeasure.ext
  intro B hB
  rw [VectorMeasure.map_apply _ hk hB, VectorMeasure.map_apply _ hj (hk hB),
    VectorMeasure.map_apply _ (hk.comp ha) hB, ← Set.preimage_comp]
  congr 2
  funext x
  exact referenceUV_reanchor_reanchor j k (a.positions x)

/-- Re-pinning commutes with forming the complete signed selection sum. -/
theorem referenceUV_anchoredCoefficient_map_reanchor [MeasurableSub₂ G]
    (s : Finset A) (a : A → ReferenceUVSelectedCoefficient X G I V)
    (c : ℂ) (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (j k : I)
    (hp : ∀ i ∈ s, Measurable (a i).positions) :
    (referenceUV_anchoredCoefficient s a c L hL M h n j).map (referenceUV_reanchor k) =
      referenceUV_anchoredCoefficient s a c L hL M h n k := by
  unfold referenceUV_anchoredCoefficient
  rw [VectorMeasure.map_smul]
  congr 1
  change VectorMeasure.mapGm (referenceUV_reanchor k) (∑ i ∈ s, (a i).anchoredLog L hL M h n j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => (a i).anchoredLog_map_reanchor L hL M h n j k (hp i hi)

end TiltedIsing.Impl.RG
