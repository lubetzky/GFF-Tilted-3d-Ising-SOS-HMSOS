-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedDatumPairs
public import TiltedIsing.Impl.Reference.PlaneBranchSumFlav
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedHistoryFourier
import Mathlib.Tactic

/-! # Flavour-charge cancellation of ordinary rows at the prescribed ratio -/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section History

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- If no permutation of the pairs matches the chiralities, the connected Wick sum of every placed
configuration vanishes. -/
theorem planeConnectedWickSumAtRatio_eq_zero_of_mismatch
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src)
    (hmis : ∀ σ : Equiv.Perm (Fin q), ∃ i, χ (σ i) ≠ ψ i) :
    planeConnectedWickSumAtRatio D g j A pick χ ψ dirs P = 0 := by
  unfold planeConnectedWickSumAtRatio
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs
  · unfold gaussianMomentCoefficient
    obtain ⟨i, hi⟩ := hmis σ
    generalize hC : nativeSquarePlanarPlacementCovarianceAtRatio D g j χ ψ (placedBlack pick P)
        (placedWhite pick P) (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
        (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2) = C
    have h0 : C (σ i) i = 0 := by
      rw [← hC]
      simp [nativeSquarePlanarPlacementCovarianceAtRatio, hi]
    rw [Finset.prod_eq_zero (f := fun i => C (σ i) i) (Finset.mem_univ i) h0, mul_zero]
  · rfl

/-- If no permutation of the pairs matches the chiralities, the summed plane history row vanishes,
given the finite mass of the placed history densities. -/
theorem planeHistoryRowSumAtRatio_eq_zero_of_mismatch
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖g‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hint : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hmis : ∀ σ : Equiv.Perm (Fin q), ∃ i, χ (σ i) ≠ ψ i) :
    planeHistoryRowSumAtRatio D g j A pick root χ ψ dirs keepSource anchor U factor = 0 := by
  have hfinH (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      IsFiniteMeasure (nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j g) A pick H
        root χ ψ dirs keepSource anchor U factor).variation :=
    planeHistoryRow_variation_finite_atRatio D g j hz A pick root χ ψ dirs keepSource anchor U factor H
      (hint H)
  have hfin : IsFiniteMeasure
      (planeHistoryRowSumAtRatio D g j A pick root χ ψ dirs keepSource anchor U factor).variation := by
    refine isFiniteMeasure_of_le (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      (nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j g) A pick H
        root χ ψ dirs keepSource anchor U factor).variation) ?_
    · exact VectorMeasure.variation_finsetSum_le _ _
  refine VectorMeasure.ext fun S hS => ?_
  have hread := planeHistoryRowSum_readout_of_integrable_atRatio D g j hz A pick root χ ψ dirs keepSource
    anchor U factor hint (S.indicator fun _ => (1 : ℂ)) (measurable_const.indicator hS) 1
    (fun z => by by_cases hzS : z ∈ S <;> simp [hzS])
  have hW : ∀ P : PlacedBlocks f src, planeConnectedWickSumAtRatio D g j A pick χ ψ dirs P = 0 :=
    fun P => planeConnectedWickSumAtRatio_eq_zero_of_mismatch D g j A pick χ ψ dirs P hmis
  simp only [hW, mul_zero, integral_zero] at hread
  rw [VectorMeasure.integral_indicator_const _ hS] at hread
  simpa using hread

theorem planeHistoryRowSumAtRatio_eq_zero_of_exists_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ)
    (v : Fin (r + 1)) (hv : U v = 0) :
    planeHistoryRowSumAtRatio D g j A pick root χ ψ dirs keepSource anchor U factor = 0 := by
  unfold planeHistoryRowSumAtRatio
  refine Finset.sum_eq_zero fun H _ => ?_
  rw [nativePositionPlacedHistoryRow_plane_atRatio, referenceUV_coefficientProduct_eq_zero_of_exists U v hv,
    pinnedHistoryPushforward_zero]

end History

section Retained

variable {r : ℕ} {f : Fin (r + 1) → ℕ} {β : ∀ v, Fin (f v) → Bool × Bool}

theorem NativePositionRetainedSubset.planeHistoryRowSumAtRatio_eq_zero_of_not_neutral
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖g‖ ≤ 1 / 2)
    {src : Fin (r + 1) → ℕ} {m : ℕ} (K : NativePositionRetainedSubset f β)
    (hblocks : ∀ v, PlaneFlavourNeutral D (β v)) (hK : ¬ PlaneFlavourNeutral D K.colors)
    (root : Fin (r + 1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin K.degree ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hint : ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio D g j K.occurrences K.pick
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
          H.1.val H.2.val (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) :
    planeHistoryRowSumAtRatio D g j K.occurrences K.pick root
      (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
      (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs keepSource
      anchor U factor = 0 :=
  planeHistoryRowSumAtRatio_eq_zero_of_mismatch D g j hz K.occurrences K.pick root _ _ dirs keepSource
    anchor U factor hint (K.mismatch_of_not_neutral D hblocks hK)

end Retained

theorem planeTermAtRatio_eq_zero_of_exists_zero (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r : ℕ}
    (cc : ℕ → ℂ) {fb : Fin (r + 1) → ℕ} (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (root : Fin (r + 1)) (factor : ℂ)
    (K : NativePositionRetainedSubset fb colb) (v₀ : Fin (r + 1)) (hv : Ub v₀ = 0) :
    planeTermAtRatio D g j cc colb Ub dirb α u root factor K = 0 := by
  unfold planeTermAtRatio
  split_ifs with hdeg
  · rw [planeHistoryRowSumAtRatio_eq_zero_of_exists_zero D g j K.occurrences K.pick root _ _ _ _ _ Ub
      factor v₀ hv, planeOutputTerm_zero]
    simp
  · rfl

theorem planeTermAtRatio_eq_zero_of_not_neutral_output (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖g‖ ≤ 1 / 2) {r : ℕ} (cc : ℕ → ℂ) {fb : Fin (r + 1) → ℕ}
    (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (Ub v).variation]
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (root : Fin (r + 1)) (factor : ℂ)
    (K : NativePositionRetainedSubset fb colb) (hblocks : ∀ v, PlaneFlavourNeutral D (colb v))
    (hα : ∑ k, referenceFlavorCharge (α k) ≠ 0)
    (hint : K.degree = m + 2 → ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks fb (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio D g j K.occurrences K.pick
          (fun i => (colb (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb
          H.1.val H.2.val (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct Ub).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) :
    planeTermAtRatio D g j cc colb Ub dirb α u root factor K = 0 := by
  unfold planeTermAtRatio
  split_ifs with hdeg
  · by_cases hK : PlaneFlavourNeutral D K.colors
    · rw [planeOutputTerm_eq_zero_of_not_neutral D K.colors hK _ _ _ _ ?_]
      · simp
      · intro h
        apply hα
        rw [← h]
        exact (Fintype.sum_equiv (finCongr hdeg) _ _ (fun a => rfl)).symm
    · rw [K.planeHistoryRowSumAtRatio_eq_zero_of_not_neutral D g j hz hblocks hK root dirb (noSource r)
        (.inl ⟨0, K.degree_pos⟩) Ub factor (hint hdeg), planeOutputTerm_zero]
      simp
  · rfl

end TiltedIsing.Impl.Reference.Packet7R1
