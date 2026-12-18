-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteHistoryPair
public import TiltedIsing.Impl.RG.WardTwoRootHaarImages
import TiltedIsing.Impl.Reference.ContinuumPinnedPair

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1

/-- Absolute positions with two fixed marked vertices and one
translation per ordinary vertex. -/
@[expose] noncomputable def wardTwoRootPlacement {n : ℕ} {J : Fin (n+2) → Type*}
    (T : ℝ) [Fact (0 < T)] (y : ∀ i, J i → ℝ × ℝ) (z : Fin n → ReferenceUVSquareTorus T)
    (i : Fin (n+2)) (l : J i) : ℝ × ℝ :=
  let G := ReferenceUVSquareTorus T
  y i l + referenceUV_squareCellLift T
    (Fin.cons (α := fun _ => G) 0 (Fin.cons (α := fun _ => G) 0 z) i)

private theorem wardTwoRootPlacement_measurable {n : ℕ} {J : Fin (n+2) → Type*}
    (T : ℝ) [Fact (0 < T)] :
    Measurable (fun p : (∀ i, J i → ℝ × ℝ) × (Fin n → ReferenceUVSquareTorus T) =>
      wardTwoRootPlacement T p.1 p.2) := by
  let G := ReferenceUVSquareTorus T
  have htr (i : Fin (n+2)) : Measurable (fun z : Fin n → G =>
      Fin.cons (α := fun _ => G) 0 (Fin.cons (α := fun _ => G) 0 z) i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using measurable_const (a := (0 : G))
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [Fin.cons_succ, Fin.cons_zero] using measurable_const (a := (0 : G))
      · simpa only [Fin.cons_succ] using measurable_pi_apply j
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro l
  have hEval : Measurable (fun y : ∀ i, J i → ℝ × ℝ => y i) := measurable_pi_apply i
  have hLeft : Measurable (fun p : (∀ i, J i → ℝ × ℝ) × (Fin n → G) => p.1 i l) :=
    ((measurable_pi_apply l).comp hEval).comp measurable_fst
  exact hLeft.add ((referenceUV_squareCellLift_measurable T).comp ((htr i).comp measurable_snd))

/-- The signed two-root coefficient is the pushforward of the actual
labelled history over the ordinary translations. The retained fields
and source labels are projected from the same absolute positions. -/
@[expose] noncomputable def wardTwoRootAbsoluteHistoryRow
    {n q t d s : ℕ} {f src : Fin (n+2) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D/2*L)]
    (A : GaussianOccurrenceFamily (Fin (n+2)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (a : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin t ⊕ Fin s) → ℝ × ℝ) ℂ :=
  let T := packet7InitialRadius D/2*L
  let G := ReferenceUVSquareTorus T
  let out (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    Sum.elim (fun l => y (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
      (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let raw := wardAbsoluteHistoryWordTest D g j L A e a H.1.val H.2.val pick χ ψ dirs keepSource (fun _ => 1)
  pinnedHistoryPushforward (referenceUV_coefficientProduct U)
    (Measure.pi (fun _ : Fin n => (volume : Measure G)))
    (fun p => raw (wardTwoRootPlacement T p.1 p.2))
    (fun p => out (wardTwoRootPlacement T p.1 p.2))

/-- Pairing the signed two-root coefficient restores exactly the
ordinary inputs in the native exterior-word readout. -/
theorem wardTwoRootAbsoluteHistory_pair_eq
    {n q t d s : ℕ} {f src : Fin (n+2) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D/2*L)]
    (A : GaussianOccurrenceFamily (Fin (n+2)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (a : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (hImage : ∀ z (k : Fin t ⊕ Fin s → ℤ × ℤ),
      F (fun l => z l + referenceUV_imageDisplacement (packet7InitialRadius D/2*L) (k l)) =
        referenceUV_liftSign k * F z) :
    let T := packet7InitialRadius D/2*L
    let V (i : Fin (n+2)) := if i.val < 2 then U i else referenceUV_restoreCoefficient T (U i)
    let row := wardTwoRootAbsoluteHistoryRow D g j L A e a pick χ ψ dirs keepSource H U
    let word := wardAbsoluteHistoryWordTest D g j L A e a H.1.val H.2.val pick χ ψ dirs keepSource F
    IsFiniteMeasure row.variation ∧
      (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; row]) =
        ∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V] := by
  intro T V row word
  let G := ReferenceUVSquareTorus T
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let μ := referenceUV_coefficientProduct U
  let ν := Measure.pi (fun _ : Fin n => (volume : Measure G))
  let shift (p : Y × (Fin n → G)) := wardTwoRootPlacement T p.1 p.2
  let out (y : Y) := Sum.elim
    (fun l => y (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
    (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let raw := wardAbsoluteHistoryWordTest D g j L A e a H.1.val H.2.val pick χ ψ dirs keepSource (fun _ => 1)
  have hOut : Measurable out := by
    apply Measurable.of_eval
    rintro (l | l)
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  obtain ⟨hRaw, K, hRawB⟩ := wardAbsoluteHistoryWordTest_measurable_bounded
    D g j L hL A e a pick χ ψ dirs keepSource anchor H (fun _ => 1) measurable_const 1
      (fun _ => norm_one.le)
  obtain ⟨hw, B', hWB⟩ := wardAbsoluteHistoryWordTest_measurable_bounded
    D g j L hL A e a pick χ ψ dirs keepSource anchor H F hF B hB
  have hWord (y : Y) : word y = F (out y) * raw y := by
    simp only [word, raw, out, wardAbsoluteHistoryWordTest, one_mul]
    rfl
  have hp := wardCoefficientProduct_pair_of_twoRootHaar_of_images T U word hw B' hWB
    (wardAbsoluteHistoryWordTest_add_images D g j L hL A e a H.1.val H.2.val pick χ ψ dirs
      keepSource F hImage)
  have hShift : Measurable shift := wardTwoRootPlacement_measurable T
  haveI : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  have hi : Integrable (raw ∘ shift) (μ.variation.prod ν) :=
    Integrable.of_bound (hRaw.comp hShift).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun p => hRawB (shift p))
  have hSpec := pinnedHistoryPushforward_spec μ ν (raw ∘ shift) (hRaw.comp hShift)
    hi (out ∘ shift) (hOut.comp hShift)
  refine ⟨hSpec.1, ?_⟩
  rw [show row = pinnedHistoryPushforward μ ν (raw ∘ shift) (out ∘ shift) from rfl,
    hSpec.2.2 F hF B hB]
  dsimp only at hp
  rw [hp]
  simp only [Function.comp_apply, hWord, shift]
  rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
