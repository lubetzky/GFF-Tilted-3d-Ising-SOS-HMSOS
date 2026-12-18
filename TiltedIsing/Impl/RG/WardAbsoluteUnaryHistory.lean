-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneEmptyHistory
public import TiltedIsing.Impl.RG.WardAbsoluteHistoryMass
import all TiltedIsing.Impl.Reference.PositionPlaneEmptyHistory
import Mathlib.Tactic

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- A single vertex has exactly one spanning-tree history, irrespective
of the number of pairs in its residual determinant. -/
theorem nativePositionOneVertex_history_card (q : ℕ) (b w : Fin q → Fin 1) :
    Fintype.card (JetKernelOneStepWickHistories b w) = 1 := by
  classical
  have hEmpty : (∅ : Finset (ForestPair (Fin 1))) ∈ wickSpanningTrees :=
    empty_mem_wickSpanningTrees
  let H₀ : JetKernelOneStepWickHistories b w := by
    refine ⟨⟨∅, hEmpty⟩, ?_⟩
    change {h : ContractionHistory q (∅ : Finset (ForestPair (Fin 1))).toList.length //
      h ∈ compatibleContractionHistories (∅ : Finset (ForestPair (Fin 1))).toList b w}
    rw [Finset.toList_empty]
    exact ⟨(), Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩
  have hUnique (H : JetKernelOneStepWickHistories b w) : H = H₀ := by
    have hlen := nativePositionOneVertex_history_length H
    obtain ⟨⟨S, hS⟩, h⟩ := H
    change S.toList.length = 0 at hlen
    have hS₀ : S = ∅ := Finset.card_eq_zero.mp (by simpa using hlen)
    subst S
    refine Sigma.ext (show (⟨∅, hS⟩ : {S // S ∈ wickSpanningTrees}) = H₀.1 from
      Subtype.ext rfl) ?_
    apply heq_of_eq
    apply Subtype.ext
    have hSub (r : ℕ) (hr : r = 0) : Subsingleton (ContractionHistory q r) := by
      subst r
      exact inferInstanceAs (Subsingleton Unit)
    exact (hSub _ hlen).elim _ _
  let : Unique (JetKernelOneStepWickHistories b w) := ⟨⟨H₀⟩, hUnique⟩
  exact Fintype.card_unique

/-- The one-vertex signed density is the determinant of the full
contracted covariance block times the exterior permutation sign. -/
theorem nativePositionOneVertex_density_det {q t : ℕ}
    (A : GaussianOccurrenceFamily (Fin 1) (q+q+t)) (C : Matrix (Fin q) (Fin q) ℂ)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
    nativePositionHistoryDensity A C H.1.val H.2.val = A.wickSign * C.det := by
  classical
  let S := H.1.val
  let h := H.2.val
  have hlen : S.toList.length = 0 := nativePositionOneVertex_history_length H
  have hS₀ : S = ∅ := Finset.card_eq_zero.mp (by simpa using hlen)
  have hEmpty {r : ℕ} (hr : r = 0) (H' : ContractionHistory q r) :
      contractionHistorySign H' = 1 ∧ contractionCovarianceProduct C H' = 1 := by
    subst r
    exact ⟨rfl, rfl⟩
  have hIndices {r : ℕ} (hr : r = 0) (H' : ContractionHistory q r) (i : Fin q) :
      contractionResidualBlack H' ((finCongr (show q-r = q by simp [hr])).symm i) = i ∧
      contractionResidualWhite H' ((finCongr (show q-r = q by simp [hr])).symm i) = i := by
    subst r
    exact ⟨rfl, rfl⟩
  let e := finCongr (show q - S.toList.length = q by simp [hlen])
  have hDet (v : S → ℝ) :
      (wickResidualMatrix S A.blackVertex A.whiteVertex C v h).det = C.det := by
    rw [← Matrix.det_reindex_self e]
    congr 1
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, wickResidualMatrix]
    rw [Subsingleton.elim (A.blackVertex _) (A.whiteVertex _), forestInterpolation_diag,
      Complex.ofReal_one, one_mul]
    exact congrArg₂ C ((hIndices hlen h i).1) ((hIndices hlen h j).2)
  change nativePositionHistoryDensity A C S h = _
  obtain ⟨hs, hp⟩ := hEmpty hlen h
  simp only [nativePositionHistoryDensity, hs, hp, Units.val_one, Int.cast_one, mul_one, hDet,
    setIntegral_const]
  have hVol : volume (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  simp [measureReal_def, hVol]

/-- Testing one absolute unary history reads the retained slots of the
incoming position configuration against its signed determinant density. -/
theorem wardAbsoluteUnaryHistory_pair
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {q t m : ℕ} {f src : Fin 1 → ℕ} (A : GaussianOccurrenceFamily (Fin 1) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (pin : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let out (y : Y) : (Fin t ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun l => y (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
        (fun l => y (keepSource l).1 (.inr (keepSource l).2))
    let den (y : Y) := factor * (A.wickSign *
      (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
        (fun h => y (pick (.inl h)).1 (.inl (pick (.inl h)).2))
        (fun h => y (pick (.inr (.inl h))).1 (.inl (pick (.inr (.inl h))).2))
        (fun h => dirs (pick (.inl h)).1 (pick (.inl h)).2)
        (fun h => dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2)).det)
    let row := nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
      A pick H 0 χ ψ dirs keepSource pin U factor
    Measurable den → (referenceUV_coefficientProduct U).Integrable den →
    ∀ (T : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ℂ), Measurable T → ∀ K : ℝ, (∀ z, ‖T z‖ ≤ K) →
      (∫ᵛ z, T z ∂[ContinuousLinearMap.mul ℝ ℂ; row]) =
        ∫ᵛ y, T (out y) * den y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  intro Y out den row hDen hInt T hT K hK
  let μ := referenceUV_coefficientProduct U
  haveI : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  let X := Fin H.1.val.toList.length → ℝ × ℝ
  let ν : Measure X := Measure.pi fun _ =>
    volume.restrict (Metric.closedBall (0 : ℝ × ℝ) ((packet7InitialRadius D/2*L)/2))
  let : IsEmpty (Fin H.1.val.toList.length) :=
    Fin.isEmpty_iff.mpr (nativePositionOneVertex_history_length H)
  let : IsProbabilityMeasure ν := ⟨Measure.pi_empty_univ _⟩
  have hEval (i : Fin 1) (l : Fin (f i) ⊕ Fin (src i)) : Measurable (fun x : Y => x i l) :=
    (measurable_pi_apply l).comp (measurable_pi_apply i)
  have hOut : Measurable out := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact hEval (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2)
    | inr l => exact hEval (keepSource l).1 (.inr (keepSource l).2)
  have hRow : row = pinnedHistoryPushforward μ ν (den ∘ Prod.fst) (out ∘ Prod.fst) := by
    simp only [row, nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow,
      wardAbsoluteShellGeometry, nativePositionShellGeometryT, nativePositionOneVertex_historyPlacement,
      one_mul, id_eq]
    apply congrArg (fun F => pinnedHistoryPushforward μ ν F (out ∘ Prod.fst))
    funext p
    exact congrArg (factor * ·) (nativePositionOneVertex_density_det A _ H)
  rw [hRow, (pinnedHistoryPushforward_spec μ ν (den ∘ Prod.fst) (hDen.comp measurable_fst)
    (hInt.comp_fst ν) (out ∘ Prod.fst) (hOut.comp measurable_fst)).2.2 T hT K hK]
  simp only [Function.comp_apply, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul, μ]

end TiltedIsing.Impl.RG.Weak51.WardMerger
