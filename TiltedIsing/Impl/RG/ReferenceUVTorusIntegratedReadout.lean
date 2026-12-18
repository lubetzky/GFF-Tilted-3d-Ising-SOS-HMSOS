-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSelectedLogAssembly
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import Mathlib.Tactic

/-! # Integrated retained-slot and contraction sum

At fixed coupling and source orders all the bare selections and BBF
contraction histories are finite. The integrated readout includes a
common spatial multiplier and arbitrary surviving vectors.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- One exterior coordinate of the complete positionwise cumulant
on the common Fourier carrier. The surviving probes share that carrier. -/
@[expose] noncomputable def referenceUV_bareFourierCumulantCoord
    {r q d : ℕ} (L : ℝ) (hL : 0 < L) (χ : Fin q → Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (x : ReferenceUVBarePositions r q) : ℂ :=
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let B := fun i => referenceUV_positionProbe L hL M (referenceUV_bareChirality χ (slot i))
    (x (referenceUV_bareSite (slot i)))
  let W := fun i => referenceUV_positionProbe L hL M (referenceUV_bareChirality χ (slot i))
    (-x (referenceUV_bareSite (slot i)))
  let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
  let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
    (fun i => (0,E x i))
  (monomialBasis d).coord u
    (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
      (a.insertion (G ∘ F)))

/-- Integrating the complete tested Fourier cumulant gives the exact
finite sum of tested, signed BBF terms for those bare insertions. -/
theorem referenceUV_bareFourierCumulant_integral_eq_markedIntegrals_of_integrable
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (j : Fin u.card ⊕ Fin q)
    (μ : Measure (ReferenceUVBarePositions r q)) (T : ReferenceUVBarePositions r q → ℂ) :
    let D := referenceUV_bareFourierCumulantCoord L hL χ M h n u E
    let A := fun s : {s // s ∈ referenceUV_bareSelections r q u.card} =>
      referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
    (∀ s S, S ∈ wickSpanningTrees → ∀ H ∈ compatibleContractionHistories S.toList
      (A s).occurrences.blackVertex (A s).occurrences.whiteVertex,
      Integrable (fun x => T x * (A s).markedDensity L hL M h n S H x) μ) →
    (∫ x, T x * D x ∂μ) =
      ∑ s, ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        (A s).occurrences.blackVertex (A s).occurrences.whiteVertex,
          ∫ x, T x * (A s).markedDensity L hL M h n S H x ∂μ := by
  classical
  dsimp only
  intro hi
  simp_rw [referenceUV_bareFourierCumulantCoord,
    referenceUV_bareFourierCumulant_coord_eq_selectedLogs L hL v χ M h n u E j,
    ReferenceUVSelectedCoefficient.logDensity_eq_markedSum, Finset.mul_sum]
  rw [integral_finsetSum _ (fun s _ =>
    integrable_finsetSum _ fun S hS => integrable_finsetSum _ fun H hH => hi s S hS H hH)]
  apply Finset.sum_congr rfl
  intro s _
  rw [integral_finsetSum _ (fun S hS => integrable_finsetSum _ fun H hH => hi s S hS H hH)]
  exact Finset.sum_congr rfl fun S hS => integral_finsetSum _ (fun H hH => hi s S hS H hH)

/-- In the full fundamental cell the selected BBF densities can be
integrated against any continuous common multiplier. Integrability
follows from compactness even for position-dependent surviving probes. -/
theorem referenceUV_bareFourierCumulant_fullCell_integral_eq_markedIntegrals
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (hE : ∀ i, Continuous fun x => E x i) (j : Fin u.card ⊕ Fin q)
    (T : ReferenceUVBarePositions r q → ℂ) (hT : Continuous T) :
    let μ := Measure.pi fun _ : Fin (2*r+q) =>
      volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let D := referenceUV_bareFourierCumulantCoord L hL χ M h n u E
    let A := fun s : {s // s ∈ referenceUV_bareSelections r q u.card} =>
      referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
    (∫ x, T x * D x ∂μ) =
      ∑ s, ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        (A s).occurrences.blackVertex (A s).occurrences.whiteVertex,
          ∫ x, T x * (A s).markedDensity L hL M h n S H x ∂μ := by
  dsimp only
  apply referenceUV_bareFourierCumulant_integral_eq_markedIntegrals_of_integrable
    L hL v χ M h n u E j
  intro s S hS H _
  let A := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
  let C := fun x => referenceUV_torusOccurrenceCovariance L hL M h n
    A.blackChirality A.whiteChirality (A.blackPosition x) (A.whitePosition x)
  have hprobe (i : Fin A.retainedSlots) : Continuous (fun x => A.retainedProbes x i) := by
    dsimp only [A, referenceUV_bareSelectedCoefficient_withProbes]
    exact hE _
  have hcov (i k : Fin A.contractedPairs) : Continuous (fun x => C x i k) := by
    have hb : Continuous (fun x => A.blackPosition x i) := by
      dsimp only [A, referenceUV_bareSelectedCoefficient_withProbes, referenceUV_bareSelectedCoefficient]
      apply continuous_apply
    have hw : Continuous (fun x => A.whitePosition x k) := by
      dsimp only [A, referenceUV_bareSelectedCoefficient_withProbes, referenceUV_bareSelectedCoefficient]
      apply continuous_apply
    simp only [C, referenceUV_torusOccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · have hc : Continuous (referenceUV_spatialBand L hL M h n (A.blackChirality i)) := by
        unfold referenceUV_spatialBand referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
        fun_prop
      exact (hc.comp (hb.sub hw)).neg
    · exact continuous_const
  have hD : Continuous (A.markedDensity L hL M h n S H) :=
    referenceUV_markedDensity_continuous_of_probes A.occurrences A.retainedProbes hprobe
      A.monomial C hcov S hS H
  rw [← Measure.restrict_pi_pi]
  exact (hT.mul hD).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

/-- At coupling order r and source degree q, the actual coefficient
family has no components above the bare fermion degree. -/
theorem referenceUV_torusCoefficient_eq_zero_of_bareDegree_lt
    {r q f : ℕ} (hf : 4*r + 2*q < f)
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j = 0 := by
  have : IsEmpty {s // s ∈ referenceUV_bareSelections r q f} :=
    ⟨fun s => by
      have hcount := referenceUV_bareSelectedCoefficient_count L v χ s j
      omega⟩
  simp [referenceUV_torusCoefficient, referenceUV_symmetrizeCoefficient,
    referenceUV_torusOrderedCoefficient, referenceUV_anchoredCoefficient]

end TiltedIsing.Impl.RG
