-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCodeAction
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLimitSupport
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-! # Extending mixing of complete SOS windows to measurable events -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical symmDiff
noncomputable section

/-- Mixing of the unconditioned law of the reference and normalized
complete histories, with the spatial action on the actual code. -/
def SosHistoryJointMixing (Q : ProbabilityMeasure SosHistoryJointRecord) : Prop :=
  ∀ (E F : Set SosHistoryJointRecord), MeasurableSet E → MeasurableSet F →
    Tendsto (fun u : HexCoord =>
      (Q : Measure SosHistoryJointRecord).real (E ∩ sosHistoryJointSpatialShift u ⁻¹' F))
      cofinite (𝓝 ((Q : Measure SosHistoryJointRecord).real E *
        (Q : Measure SosHistoryJointRecord).real F))

private theorem real_diff_le_symmDiff (μ : Measure SosHistoryJointRecord)
    [IsProbabilityMeasure μ] {E F : Set SosHistoryJointRecord}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    |μ.real E - μ.real F| ≤ μ.real (symmDiff E F) := by
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := E) hF
  have h₂ := measureReal_inter_add_sdiff (μ := μ) (s := F) hE
  rw [measureReal_symmDiff_eq (μ := μ) hE hF, ← h₁, ← h₂, Set.inter_comm F E, abs_le]
  have ha : 0 ≤ μ.real (E \ F) := measureReal_nonneg
  have hb : 0 ≤ μ.real (F \ E) := measureReal_nonneg
  constructor <;> linarith

private theorem cylinder_reduce {β : ℝ} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord), x.HasCoherentLists β)
    (I : Finset SosHistoryJointIndex) (S : Set (∀ i : I, SosHistoryJointValue i.val)) :
    ∃ (A : Finset HexVertex) (C : Finset (HexVertex × HexVertex))
      (T : Set ((C → Bool) × SosPlanarHistoryObservation)),
      (I.restrict ⁻¹' S : Set SosHistoryJointRecord) =ᵐ[(Q : Measure SosHistoryJointRecord)]
        (fun x : SosHistoryJointRecord => (C.restrict (fun e => x (Sum.inl e)), x (Sum.inr A))) ⁻¹' T := by
  let A := I.toRight.biUnion id
  let C := I.toLeft
  let f (y : (C → Bool) × SosPlanarHistoryObservation) (i : I) : SosHistoryJointValue i.val :=
    match i with
    | ⟨.inl e, he⟩ => y.1 ⟨e, Finset.mem_toLeft.mpr he⟩
    | ⟨.inr W, _⟩ => sosRestrictPlanarHistoryObservation W y.2
  refine ⟨A, C, f ⁻¹' S, ?_⟩
  filter_upwards [hQ] with x hx
  have he : f (C.restrict (fun e => x (Sum.inl e)), x (Sum.inr A)) = I.restrict x := by
    funext i
    obtain ⟨i, hi⟩ := i
    cases i with
    | inl e => rfl
    | inr W =>
      exact hx.2 W A (fun v hv => Finset.mem_biUnion.mpr ⟨W, Finset.mem_toRight.mpr hi, hv⟩)
  exact propext (by change I.restrict x ∈ S ↔ f _ ∈ S; rw [he])

private theorem exists_completeWindow_event (β : ℝ) (Q : ProbabilityMeasure SosHistoryJointRecord)
    (hQ : ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord), x.HasCoherentLists β)
    {E : Set SosHistoryJointRecord} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Finset HexVertex) (C : Finset (HexVertex × HexVertex))
      (T : Set ((C → Bool) × SosPlanarHistoryObservation)),
      (Q : Measure SosHistoryJointRecord).real
        (symmDiff E ((fun x : SosHistoryJointRecord =>
          (C.restrict (fun e => x (Sum.inl e)), x (Sum.inr A))) ⁻¹' T)) < δ := by
  let μ := (Q : Measure SosHistoryJointRecord)
  have hdense : μ.MeasureDense (measurableCylinders SosHistoryJointValue) :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ
      isSetAlgebra_measurableCylinders generateFrom_measurableCylinders.symm
  obtain ⟨F, hF, h⟩ := hdense.approx E hE (by finiteness) δ hδ
  obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders F).mp hF
  obtain ⟨A, C, T, he⟩ := cylinder_reduce hQ I S
  refine ⟨A, C, T, ?_⟩
  have hh : symmDiff E (cylinder I S) =ᵐ[μ]
      symmDiff E ((fun x : SosHistoryJointRecord =>
        (C.restrict (fun e => x (Sum.inl e)), x (Sum.inr A))) ⁻¹' T) := by
    filter_upwards [he] with x hx
    change (x ∈ cylinder I S) = _ at hx
    change (x ∈ symmDiff E (cylinder I S)) =
      (x ∈ symmDiff E ((fun y : SosHistoryJointRecord =>
        (C.restrict (fun e => y (Sum.inl e)), y (Sum.inr A))) ⁻¹' T))
    simp only [Set.mem_symmDiff, hx]
  rw [Measure.real, ← measure_congr hh]
  simpa only [ENNReal.toReal_ofReal hδ.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h

/-- On the coherent stationary trace, a complete history query and finitely
many reference tiles suffice to test mixing of all measurable events.
Coherence reduces any finite collection of queries to their union. -/
theorem sosHistoryJointMixing_of_completeWindow_events (β : ℝ)
    (Q : ProbabilityMeasure SosHistoryJointRecord)
    (hQ : ∀ᵐ x ∂(Q : Measure SosHistoryJointRecord), x.HasCoherentLists β)
    (hstat : ∀ u : HexCoord,
      MeasurePreserving (sosHistoryJointSpatialShift u) (Q : Measure SosHistoryJointRecord) Q)
    (hmix : ∀ (A W : Finset HexVertex) (C D : Finset (HexVertex × HexVertex))
      (S : Set ((C → Bool) × SosPlanarHistoryObservation))
      (T : Set ((D → Bool) × SosPlanarHistoryObservation)),
      let E := (fun x : SosHistoryJointRecord =>
        (C.restrict (fun e => x (Sum.inl e)), x (Sum.inr A))) ⁻¹' S
      let F := (fun x : SosHistoryJointRecord =>
        (D.restrict (fun e => x (Sum.inl e)), x (Sum.inr W))) ⁻¹' T
      Tendsto (fun u : HexCoord =>
        (Q : Measure SosHistoryJointRecord).real (E ∩ sosHistoryJointSpatialShift u ⁻¹' F))
        cofinite (𝓝 ((Q : Measure SosHistoryJointRecord).real E *
          (Q : Measure SosHistoryJointRecord).real F))) :
    SosHistoryJointMixing Q := by
  intro E F hE hF
  let μ := (Q : Measure SosHistoryJointRecord)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨A, C, S, hES⟩ := exists_completeWindow_event β Q hQ hE hδ
  obtain ⟨W, D, T, hFT⟩ := exists_completeWindow_event β Q hQ hF hδ
  let E' := (fun x : SosHistoryJointRecord =>
    (C.restrict (fun e => x (Sum.inl e)), x (Sum.inr A))) ⁻¹' S
  let F' := (fun x : SosHistoryJointRecord =>
    (D.restrict (fun e => x (Sum.inl e)), x (Sum.inr W))) ⁻¹' T
  have hm (A : Finset HexVertex) (C : Finset (HexVertex × HexVertex)) :
      Measurable (fun x : SosHistoryJointRecord =>
        (C.restrict (fun e => x (Sum.inl e)), x (Sum.inr A))) :=
    (Measurable.of_eval fun i : C => measurable_pi_apply (Sum.inl i.val)).prodMk
      (measurable_pi_apply (Sum.inr A))
  have hE' : MeasurableSet E' := (hm A C) MeasurableSet.of_discrete
  have hF' : MeasurableSet F' := (hm W D) MeasurableSet.of_discrete
  have ht := (Metric.tendsto_nhds.1 (hmix A W C D S T)) δ hδ
  filter_upwards [ht] with u hu
  let τ := sosHistoryJointSpatialShift u
  have hτ := (hstat u).measurable
  change dist (μ.real (E' ∩ τ ⁻¹' F')) (μ.real E' * μ.real F') < δ at hu
  have hFs : μ.real (symmDiff (τ ⁻¹' F) (τ ⁻¹' F')) < δ := by
    rw [← Set.preimage_symmDiff, ← map_measureReal_apply hτ (hF.symmDiff hF'), (hstat u).map_eq]
    exact hFT
  have hsub : symmDiff (E ∩ τ ⁻¹' F) (E' ∩ τ ⁻¹' F') ⊆
      symmDiff E E' ∪ symmDiff (τ ⁻¹' F) (τ ⁻¹' F') := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at *
    tauto
  have hi : dist (μ.real (E ∩ τ ⁻¹' F)) (μ.real (E' ∩ τ ⁻¹' F')) ≤ 2 * δ := by
    rw [Real.dist_eq]
    exact (real_diff_le_symmDiff μ (hE.inter (hτ hF)) (hE'.inter (hτ hF'))).trans
      ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith)))
  have hbound (U : Set SosHistoryJointRecord) : |μ.real U| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := μ)]
    exact measureReal_mono (Set.subset_univ _)
  have hj : dist (μ.real E' * μ.real F') (μ.real E * μ.real F) ≤ 2 * δ := by
    rw [Real.dist_eq]
    calc
      _ = |μ.real E' * (μ.real F' - μ.real F) + (μ.real E' - μ.real E) * μ.real F| := by
        congr 1 <;> ring
      _ ≤ |μ.real E'| * |μ.real F' - μ.real F| + |μ.real E' - μ.real E| * |μ.real F| := by
        simpa only [abs_mul] using abs_add_le (μ.real E' * (μ.real F' - μ.real F))
          ((μ.real E' - μ.real E) * μ.real F)
      _ ≤ 1 * δ + δ * 1 := by
        apply add_le_add
        · exact mul_le_mul (hbound E') (by rw [abs_sub_comm]; exact
            (real_diff_le_symmDiff μ hF hF').trans hFT.le) (abs_nonneg _) zero_le_one
        · exact mul_le_mul (by rw [abs_sub_comm]; exact
            (real_diff_le_symmDiff μ hE hE').trans hES.le) (hbound F) (abs_nonneg _) hδ.le
      _ = 2 * δ := by ring
  change dist (μ.real (E ∩ τ ⁻¹' F)) (μ.real E * μ.real F) < ε
  exact (dist_triangle4 _ (μ.real (E' ∩ τ ⁻¹' F')) (μ.real E' * μ.real F') _).trans_lt
    (by dsimp [δ] at *; linarith)

end
end TiltedIsing.Impl.Transfer
end
