-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneEmptyHistory
import Mathlib.Tactic

/-! # Signed plane pushforward for an uncontracted ordinary vertex -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem pinnedHistoryPushforward_const_fst
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y)
    [IsProbabilityMeasure m] (a : ℂ) (keep : X → Z) (hk : Measurable keep) :
    pinnedHistoryPushforward μ m (fun _ => a) (keep ∘ Prod.fst) = a • μ.map keep := by
  let ν := pinnedHistoryPushforward μ m (fun _ => a) (keep ∘ Prod.fst)
  have hspec := pinnedHistoryPushforward_spec μ m (fun _ => a)
    measurable_const (integrable_const a) (keep ∘ Prod.fst) (hk.comp measurable_fst)
  let : IsFiniteMeasure ν.variation := hspec.1
  ext s hs
  have htest := hspec.2.2 (s.indicator (fun _ => (1 : ℂ)))
    (measurable_const.indicator hs) 1 (fun z => by by_cases hz : z ∈ s <;> simp [hz])
  have hfun : (fun x => s.indicator (fun _ => (1 : ℂ)) (keep x) * a) =
      (keep ⁻¹' s).indicator (fun _ => a) := by
    funext x
    by_cases hx : keep x ∈ s <;> simp [hx]
  simp only [Function.comp_apply, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at htest
  rw [hfun, VectorMeasure.integral_indicator_const _ (hk hs)] at htest
  rw [VectorMeasure.integral_indicator_const _ hs] at htest
  simpa [ContinuousLinearMap.mul_apply', smul_eq_mul, VectorMeasure.map_apply _ hk hs] using htest

/-- With no pair, the plane history is the incoming signed coefficient
reindexed to its retained slots and pinned there, with the actual Wick sign. -/
theorem nativePositionPlaneOneVertex_historyRow
    {t : ℕ} {f : Fin 1 → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin 1) (0+0+t))
    (pick : Fin 0 ⊕ (Fin 0 ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (pin : Fin t ⊕ Fin 0)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ) :
    let output (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (k : Fin t ⊕ Fin 0) :=
      k.elim (fun a => let v := pick (.inr (.inr a)); y v.1 (.inl v.2)) Fin.elim0
    nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H 0
      Fin.elim0 Fin.elim0 dirs Fin.elim0 pin U factor =
      (factor * A.wickSign) • (referenceUV_coefficientProduct U).map
        (referenceUV_reanchor pin ∘ output) := by
  intro output
  let μ := referenceUV_coefficientProduct U
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  let X := Fin H.1.val.toList.length → ℝ × ℝ
  let m : Measure X := Measure.pi fun _ => volume
  let : IsEmpty (Fin H.1.val.toList.length) :=
    Fin.isEmpty_iff.mpr (nativePositionOneVertex_history_length H)
  let : IsProbabilityMeasure m := ⟨Measure.pi_empty_univ _⟩
  have hOutput : Measurable output := by
    refine Measurable.of_eval fun k => ?_
    obtain a | a := k
    · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    · exact a.elim0
  unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
  have hp (y : (∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) × X) :
      nativePositionHistoryPlacement A pick H 0 y.1 y.2 = y.1 :=
    nativePositionOneVertex_historyPlacement A pick H 0 y.1 y.2
  have hDensity (C : Matrix (Fin 0) (Fin 0) ℂ) :
      nativePositionHistoryDensity A C H.1.val H.2.val = A.wickSign :=
    nativePositionOneVertex_emptyHistory_density A C H
  have hSource (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
      (fun l : Fin 0 =>
        let v : Σ i : Fin 1, Fin 0 := Fin.elim0 l
        y v.1 (.inr v.2)) =
        (Fin.elim0 : Fin 0 → ℝ × ℝ) :=
    funext fun l => l.elim0
  simp only [hp, nativePositionShellGeometryP, one_mul, hDensity, hSource]
  change pinnedHistoryPushforward μ m (fun _ => factor * A.wickSign)
    ((referenceUV_reanchor pin ∘ output) ∘ Prod.fst) = _
  exact pinnedHistoryPushforward_const_fst μ m _ _
    ((referenceUV_reanchor_measurable pin).comp hOutput)

/-- Evaluating the only vertex in the coefficient product recovers its
incoming signed measure, including the mass of atoms on diagonals. -/
theorem nativePositionOneVertex_coefficientProduct_map_eval
    {X : Fin 1 → Type*} [∀ i, MeasurableSpace (X i)]
    (U : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (U i).variation] :
    (referenceUV_coefficientProduct U).map (fun y => y 0) = U 0 := by
  classical
  let μ := referenceUV_coefficientProduct U
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  ext s hs
  let e : (∀ i, X i) → X 0 := fun y => y 0
  have he : Measurable e := measurable_pi_apply 0
  change (μ.map e) s = U 0 s
  rw [VectorMeasure.map_apply _ he hs]
  let tests : ∀ i, X i → ℂ := Fin.cases
    (s.indicator (fun _ => (1 : ℂ))) (fun i => i.elim0)
  have hint (i : Fin 1) : (U i).Integrable (tests i) := by
    have hi := Fin.eq_zero i
    subst i
    exact (integrable_const (1 : ℂ)).indicator hs
  have h := referenceUV_coefficientProduct_pair U tests hint
  rw [Fin.prod_univ_one] at h
  have hTest : (fun y => ∏ i, tests i (y i)) =
      (e ⁻¹' s).indicator (fun _ => (1 : ℂ)) := by
    funext y
    rw [Fin.prod_univ_one]
    rfl
  rw [hTest, VectorMeasure.integral_indicator_const _ (he hs)] at h
  change (ContinuousLinearMap.mul ℝ ℂ) 1 (μ (e ⁻¹' s)) =
    (∫ᵛ x, s.indicator (fun _ => (1 : ℂ)) x ∂[ContinuousLinearMap.mul ℝ ℂ; U 0]) at h
  simpa only [VectorMeasure.integral_indicator_const _ hs, ContinuousLinearMap.mul_apply',
    one_mul] using h

end TiltedIsing.Impl.Reference.Packet7R1
