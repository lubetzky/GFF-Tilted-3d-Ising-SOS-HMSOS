-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimLeaf
import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetMass
import Mathlib.Tactic

/-! # The trimmed rows have finite variation

Step (b4-trim). The Taylor jet measure of a finite measure whose displacement factor is
integrable has finite variation: its variation is bounded by the first moment of the displacement
factor (`referencePlanar_p115_taylorJetMeasure_weightedVariation_le` with the constant weight).
Consequently every branch of the plane trim of a block with finite second moments has finite
variation. -/

public section

open Classical MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

theorem taylorJet_isFiniteVariation {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [SMul ℝ E] [MeasurableSMul₂ ℝ E] (k : ℕ) (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (u : X → E) (hu : Measurable u) (m : X → ℝ) (hm : Measurable m)
    (him : Integrable m μ.variation) :
    IsFiniteMeasure (referencePlanar_p115_taylorJetMeasure k μ u m).variation := by
  have h := referencePlanar_p115_taylorJetMeasure_weightedVariation_le k μ u hu m hm
    (fun _ => (1 : ℝ≥0∞)) measurable_const (fun _ _ _ => le_rfl)
  refine ⟨?_⟩
  simp only [mul_one, lintegral_const, one_mul] at h
  exact lt_of_le_of_lt h him.2

/-- Branches of the first-order trim have finite variation. -/
theorem planeFirstTaylorRow_isFinite {f : ℕ} (pin : Fin f ⊕ Fin 0)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l, Integrable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => ‖x l - x pin‖) U.variation)
    (k : Fin f × Fin 2) :
    IsFiniteMeasure (nativePositionFirstTaylorRow (referenceUV_reanchor pin) U k).variation := by
  unfold nativePositionFirstTaylorRow
  set u : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ((Fin f ⊕ Fin 0) → ℝ × ℝ) := referenceUV_reanchor pin with hu
  have hum : Measurable u := referenceUV_reanchor_measurable pin
  obtain ⟨i, a⟩ := k
  have h1 : Continuous fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => (u x (.inl i)) :=
    (continuous_apply _).sub (continuous_apply pin)
  have hmc : Continuous fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ =>
      (![(u x (.inl i)).1, (u x (.inl i)).2] : Fin 2 → ℝ) a := by
    fin_cases a
    · exact h1.fst
    · exact h1.snd
  refine taylorJet_isFiniteVariation 0 U u hum _ hmc.measurable ?_
  refine (hmom (.inl i)).mono' hmc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have e1 : ‖(u x (.inl i)).1‖ ≤ ‖x (.inl i) - x pin‖ := by
    have := norm_fst_le (u x (.inl i)); simpa [hu, referenceUV_reanchor] using this
  have e2 : ‖(u x (.inl i)).2‖ ≤ ‖x (.inl i) - x pin‖ := by
    have := norm_snd_le (u x (.inl i)); simpa [hu, referenceUV_reanchor] using this
  fin_cases a
  · exact e1
  · exact e2

/-- Branches of the quadratic and slope trims have finite variation. -/
theorem planeQuadraticTaylorRow_isFinite
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (power : ℕ) (moment : ℝ × ℝ → ℝ) (hmoment : Measurable moment)
    (him : Integrable (fun x => moment (quadDisplacement x)) U.variation) :
    IsFiniteMeasure (nativePositionQuadraticTaylorRow nativePositionTrimGeometryP.quadraticReanchor
      nativePositionTrimGeometryP.quadraticDisplacement power moment U).variation := by
  set φ : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_reanchor (.inl 0)
    with hφ
  have hφm : Measurable φ :=
    referenceUV_reanchor_measurable (G := ℝ × ℝ) (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 0)
  set Ũ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ := U.map φ with hŨ
  have hŨfin : IsFiniteMeasure Ũ.variation := by
    refine ⟨lt_of_le_of_lt (VectorMeasure.variation_map_le (μ := U) (φ := φ) Set.univ) ?_⟩
    rw [Measure.map_apply_of_aemeasurable hφm.aemeasurable MeasurableSet.univ]
    exact measure_lt_top _ _
  have hu : Measurable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => x (.inl 1)) := measurable_pi_apply _
  have hmm : Measurable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => moment (x (.inl 1))) :=
    hmoment.comp hu
  have hmi : Integrable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => moment (x (.inl 1))) Ũ.variation := by
    have h1 : Integrable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => moment (x (.inl 1)))
        (U.variation.map φ) := by
      rw [integrable_map_measure hmm.aestronglyMeasurable hφm.aemeasurable]
      exact him
    exact h1.mono_measure (VectorMeasure.variation_map_le)
  haveI := hŨfin
  have hT := taylorJet_isFiniteVariation power Ũ (fun x => x (.inl 1)) hu
    (fun x => moment (x (.inl 1))) hmm hmi
  unfold nativePositionQuadraticTaylorRow
  simp only [nativePositionTrimGeometryP, VectorMeasure.mapGm_apply]
  refine ⟨lt_of_le_of_lt (VectorMeasure.variation_map_le Set.univ) ?_⟩
  rw [Measure.map_apply_of_aemeasurable
    nativeQuadraticJetPin_measurableEmbedding'.measurable.aemeasurable MeasurableSet.univ]
  exact measure_lt_top _ _

theorem planeTrim_measure_isFinite_quadratic {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : f = 2)
    (hm : (0 : ℕ) = 0) (h : ordinaryJetOrder dirs = 0)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l l' : Fin f ⊕ Fin 0,
      Integrable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2) U.variation)
    (b : (NativePositionTrim.quadratic hf hm h).Branch) :
    IsFiniteMeasure ((NativePositionTrim.quadratic hf hm h).measure nativePositionTrimGeometryP U b).variation := by
  subst hf
  obtain ⟨k1, k2⟩ := b
  have hΔ : Integrable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => ‖quadDisplacement x‖ ^ 2) U.variation :=
    hmom (.inl 1) (.inl 0)
  have hcomp (a : Fin 2) : Continuous (fun v : ℝ × ℝ => nativePositionQuadraticComponent v a) := by
    fin_cases a
    · exact continuous_fst
    · exact continuous_snd
  have hcompb (a : Fin 2) (v : ℝ × ℝ) : ‖nativePositionQuadraticComponent v a‖ ≤ ‖v‖ := by
    fin_cases a
    · exact norm_fst_le v
    · exact norm_snd_le v
  change IsFiniteMeasure (nativePositionQuadraticTaylorRow
    nativePositionTrimGeometryP.quadraticReanchor
    nativePositionTrimGeometryP.quadraticDisplacement 1 (fun v => nativePositionQuadraticComponent v k1 *
      nativePositionQuadraticComponent v k2) U).variation
  refine planeQuadraticTaylorRow_isFinite U 1 _ ((hcomp k1).mul (hcomp k2)).measurable ?_
  refine hΔ.mono' (((hcomp k1).mul (hcomp k2)).comp continuous_quadDisplacement).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp, norm_mul]
  calc _ ≤ ‖quadDisplacement x‖ * ‖quadDisplacement x‖ :=
        mul_le_mul (hcompb _ _) (hcompb _ _) (norm_nonneg _) (norm_nonneg _)
    _ = _ := (sq _).symm

theorem planeTrim_measure_isFinite_slope {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : f = 2)
    (hm : (0 : ℕ) = 0) (h : ordinaryJetOrder dirs = 1)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l l' : Fin f ⊕ Fin 0,
      Integrable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2) U.variation)
    (b : (NativePositionTrim.slope hf hm h).Branch) :
    IsFiniteMeasure ((NativePositionTrim.slope hf hm h).measure nativePositionTrimGeometryP U b).variation := by
  subst hf
  have hΔ : Integrable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => ‖quadDisplacement x‖) U.variation :=
    integrable_norm_of_sq continuous_quadDisplacement.aestronglyMeasurable (hmom (.inl 1) (.inl 0))
  have hcomp (a : Fin 2) : Continuous (fun v : ℝ × ℝ => nativePositionQuadraticComponent v a) := by
    fin_cases a
    · exact continuous_fst
    · exact continuous_snd
  have hcompb (a : Fin 2) (v : ℝ × ℝ) : ‖nativePositionQuadraticComponent v a‖ ≤ ‖v‖ := by
    fin_cases a
    · exact norm_fst_le v
    · exact norm_snd_le v
  change IsFiniteMeasure (nativePositionQuadraticTaylorRow
    nativePositionTrimGeometryP.quadraticReanchor
    nativePositionTrimGeometryP.quadraticDisplacement 0 (fun v => nativePositionQuadraticComponent v
      (show Fin 2 from b)) U).variation
  refine planeQuadraticTaylorRow_isFinite U 0 _ (hcomp _).measurable ?_
  exact hΔ.mono' ((hcomp _).comp continuous_quadDisplacement).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hcompb _ _)

theorem planeTrim_measure_isFinite_quartic {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : f = 4)
    (hm : (0 : ℕ) = 0) (h : ordinaryJetOrder dirs = 0)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l l' : Fin f ⊕ Fin 0,
      Integrable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2) U.variation)
    (b : (NativePositionTrim.quartic hf hm h).Branch) :
    IsFiniteMeasure ((NativePositionTrim.quartic hf hm h).measure nativePositionTrimGeometryP U b).variation := by
  subst hf
  change IsFiniteMeasure (nativePositionFirstTaylorRow (referenceUV_reanchor (.inl (0 : Fin 4) : Fin 4 ⊕ Fin 0))
    U b).variation
  exact planeFirstTaylorRow_isFinite (.inl (0 : Fin 4)) U (fun l =>
    integrable_norm_of_sq (g := fun x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ => x l - x (.inl 0))
      (((continuous_apply l).sub (continuous_apply (Sum.inl (0 : Fin 4) : Fin 4 ⊕ Fin 0))).aestronglyMeasurable)
      (hmom l (.inl 0))) b

/-- Every branch of the plane trim of a block with finite second moments has finite variation. -/
theorem planeTrim_measure_isFinite {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l l' : Fin f ⊕ Fin 0,
      Integrable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => ‖x l - x l'‖ ^ 2) U.variation)
    (b : trim.Branch) :
    IsFiniteMeasure (trim.measure nativePositionTrimGeometryP U b).variation := by
  cases trim with
  | keep hk => change IsFiniteMeasure U.variation; infer_instance
  | quadratic hf hm h => exact planeTrim_measure_isFinite_quadratic hf hm h U hmom b
  | slope hf hm h => exact planeTrim_measure_isFinite_slope hf hm h U hmom b
  | quartic hf hm h => exact planeTrim_measure_isFinite_quartic hf hm h U hmom b
  | marked hf hm h => exact absurd hm (by decide)

end TiltedIsing.Impl.Reference.Packet7R1
end
