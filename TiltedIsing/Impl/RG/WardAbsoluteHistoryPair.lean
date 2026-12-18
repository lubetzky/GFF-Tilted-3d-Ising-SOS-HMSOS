-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteHistoryMass
public import TiltedIsing.Impl.RG.WardAbsoluteHistoryWord
public import TiltedIsing.Impl.RG.WardOrdinaryTreePair
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import TiltedIsing.Impl.Reference.ContinuumPinnedPair
import all TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTests
import Mathlib.Tactic

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1

/-- An absolute history test is measurable and bounded at a fixed
period and shell when the outgoing probe is measurable and bounded. -/
theorem wardAbsoluteHistoryWordTest_measurable_bounded
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B) :
    let word := wardAbsoluteHistoryWordTest D g j L A e u H.1.val H.2.val pick χ ψ dirs keepSource F
    Measurable word ∧ ∃ K : ℝ, ∀ y, ‖word y‖ ≤ K := by
  intro word
  let T := packet7InitialRadius D / 2*L
  let S := H.1.val
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let out (y : Y) : (Fin t ⊕ Fin s) → ℝ × ℝ :=
    Sum.elim (fun l => y (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
      (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let C (y : Y) := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
    (fun l => y (pick (.inl l)).1 (.inl (pick (.inl l)).2))
    (fun l => y (pick (.inr (.inl l))).1 (.inl (pick (.inr (.inl l))).2))
    (fun l => dirs (pick (.inl l)).1 (pick (.inl l)).2)
    (fun l => dirs (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2)
  let raw (y : Y) := referenceUV_markedDensity A id id e (C y) u S H.2.val
  let wrapped := nativeMixedLabelledRestoredWordTest D g j L A e u S H.2.val
    pick χ ψ dirs keepSource anchor (fun _ => 1)
  let sign (y : Y) := referenceUV_liftSign (referenceUV_wrapImages T anchor (out y))
  have hOut : Measurable out := by
    apply Measurable.of_eval
    rintro (l | l)
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hSign : Measurable sign :=
    (measurable_of_countable referenceUV_liftSign).comp
      ((referenceUV_wrapImages_measurable T anchor).comp hOut)
  obtain ⟨hWrapped, K, hK⟩ := mixedRestoredWordTest_measurable_bounded D g j L hL A e u
    S H.1.property H.2.val pick χ ψ dirs keepSource anchor (fun _ => 1) measurable_const 1
    (fun _ => norm_one.le)
  have hRaw (y : Y) : raw y = sign y * wrapped y := by
    change raw y = sign y * ((sign y * 1) * raw y)
    rw [mul_one, ← mul_assoc]
    change _ = (referenceUV_liftSign _ * referenceUV_liftSign _) * _
    rw [TiltedIsing.Impl.RG.liftSign_mul_self, one_mul]
  have hRawM : Measurable raw := by
    rw [show raw = fun y => sign y * wrapped y from funext hRaw]
    exact hSign.mul hWrapped
  have hRawB (y : Y) : ‖raw y‖ ≤ K := by
    rw [hRaw, norm_mul]
    have h₁ : ‖sign y‖ = 1 := by
      simpa only [toReal_enorm, ENNReal.toReal_one] using congrArg ENNReal.toReal
        (referenceUV_liftSign_enorm (referenceUV_wrapImages T anchor (out y)))
    rw [h₁, one_mul]
    exact hK y
  have hWord (y : Y) : word y = F (out y) * raw y := rfl
  have hw : Measurable word := by
    rw [show word = fun y => F (out y) * raw y from funext hWord]
    exact (hF.comp hOut).mul hRawM
  have hWB (y : Y) : ‖word y‖ ≤ B*K := by
    rw [hWord, norm_mul]
    exact mul_le_mul (hB (out y)) (hRawB y) (norm_nonneg (raw y)) ((norm_nonneg _).trans (hB (out y)))
  exact ⟨hw, B*K, hWB⟩

/-- The absolute history row reads the native covariance with the ordinary
inputs restored and the distinguished root fixed. The output probe
includes the signed period character, so this holds for nonneutral
outgoing coordinates as well. -/
theorem wardAbsoluteHistory_pair_eq_ordinaryRestored
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (hImage : ∀ z (n : Fin t ⊕ Fin s → ℤ × ℤ),
      F (fun l => z l + referenceUV_imageDisplacement (packet7InitialRadius D / 2*L) (n l)) =
        referenceUV_liftSign n * F z)
    (root : Fin (r+1))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := packet7InitialRadius D / 2*L
    let c := (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t e)
    let row := nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
      A pick H root χ ψ dirs keepSource anchor U c
    let V (i : Fin (r+1)) := if i = root then U i else referenceUV_restoreCoefficient T (U i)
    let word := wardAbsoluteHistoryWordTest D g j L A e u H.1.val H.2.val pick χ ψ dirs keepSource F
    IsFiniteMeasure row.variation ∧
      (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; row]) =
        ∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V] := by
  intro T c row V word
  let S := H.1.val
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin S.toList.length → ℝ × ℝ
  let μ := referenceUV_coefficientProduct U
  let vol : Measure X := Measure.pi (fun _ : Fin S.toList.length =>
    (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2)))
  let shifted (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let out (y : Y) : (Fin t ⊕ Fin s) → ℝ × ℝ :=
    Sum.elim (fun l => y (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
      (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let C (y : Y) := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
    (fun l => y (pick (.inl l)).1 (.inl (pick (.inl l)).2))
    (fun l => y (pick (.inr (.inl l))).1 (.inl (pick (.inr (.inl l))).2))
    (fun l => dirs (pick (.inl l)).1 (pick (.inl l)).2)
    (fun l => dirs (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2)
  let raw (y : Y) := referenceUV_markedDensity A id id e (C y) u S H.2.val
  have hOut : Measurable out := by
    apply Measurable.of_eval
    rintro (l | l)
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  obtain ⟨hRawM, K, hRawB⟩ := wardAbsoluteHistoryWordTest_measurable_bounded
    D g j L hL A e u pick χ ψ dirs keepSource anchor H (fun _ => 1) measurable_const 1
      (fun _ => norm_one.le)
  have hRawWord : wardAbsoluteHistoryWordTest D g j L A e u S H.2.val pick χ ψ dirs keepSource
      (fun _ => 1) = raw := by
    funext y
    change 1 * raw y = raw y
    exact one_mul _
  rw [hRawWord] at hRawM hRawB
  obtain ⟨hw, B', hWB⟩ := wardAbsoluteHistoryWordTest_measurable_bounded
    D g j L hL A e u pick χ ψ dirs keepSource anchor H F hF B hB
  have hWord (y : Y) : word y = F (out y) * raw y := rfl
  have hp := wardOrdinaryHistory_pair_eq_central_of_images hf T A pick H root U word hw B' hWB
    (wardAbsoluteHistoryWordTest_add_images D g j L hL A e u S H.2.val pick χ ψ dirs keepSource F hImage)
  have hShift : Measurable shifted := nativePositionHistoryPlacement_measurable A pick H root
  haveI : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  haveI : ∀ _ : Fin S.toList.length, IsFiniteMeasure
      ((volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))) :=
    fun _ => isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hi : Integrable (raw ∘ shifted) (μ.variation.prod vol) :=
    Integrable.of_bound (hRawM.comp hShift).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun p => hRawB (shifted p))
  have hRow : row = pinnedHistoryPushforward μ vol (raw ∘ shifted) (out ∘ shifted) := by
    simp only [row, nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow,
      wardAbsoluteShellGeometry, nativePositionShellGeometryT, one_mul, id_eq]
    apply congrArg (fun D => pinnedHistoryPushforward μ vol D (out ∘ shifted))
    funext p
    change c * nativePositionHistoryDensity A (C (shifted p)) S H.2.val = raw (shifted p)
    rw [mul_comm c]
    exact (referenceUV_markedDensity_eq_nativePositionHistoryDensity A (C (shifted p)) e u S H.2.val).symm
  have hSpec := pinnedHistoryPushforward_spec μ vol (raw ∘ shifted) (hRawM.comp hShift)
    hi (out ∘ shifted) (hOut.comp hShift)
  refine ⟨hRow.symm ▸ hSpec.1, ?_⟩
  rw [show (∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]) =
    ∫ᵛ y, (∫ x, word (shifted (y,x)) ∂vol) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] from hp]
  rw [hRow, hSpec.2.2 F hF B hB]
  simp only [Function.comp_apply, hWord]

end TiltedIsing.Impl.RG.Weak51.WardMerger
