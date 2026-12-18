-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOccurrenceLocalCut
public import TiltedIsing.Impl.RG.RouteBSelectedMarkedGroupedRead
import all TiltedIsing.Impl.RG.RouteBSelectedMarkedGroupedRead
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The local part of the generated marked receiver as a signed sum of grouped cuts

This is the local counterpart of `routeB_generatedMarked_hasSum_conservedCuts_of_inputMass`: the
Taylor polynomial subtracted at the receiving end, summed over the ordered occurrences, is the
sum over the grouped cuts of the cut's own local part. -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The local part is additive over a setwise convergent family. -/
theorem markedLocal_hasSum_of_setwise {I : Type*} {f m : ℕ} (D : AdaptedInfraredCutoffData)
    (d : Fin f → List (Fin 2)) (row : I → VM f (m + 1)) (V : VM f (m + 1))
    (hSet : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (V E))
    (q : Slots f (m + 1) → Plane) :
    HasSum (fun i => receiverLocal D d (row i) q) (receiverLocal D d V q) := by
  cases m with
  | zero =>
    simp only [receiverLocal]
    split_ifs
    · exact hSet univ MeasurableSet.univ
    · exact hasSum_zero
  | succ m => exact hasSum_zero

/-- The local part of the signed occurrence rows sums to the local part of the generated table. -/
theorem markedOccurrenceLocal_hasSum
    {f m : ℕ} (hf : 0 < f) (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U V : SelectedPlaneWords) (col : Fin (m + 1) → Fin 3)
    (α : Fin f → Bool × Bool) (p : Slots f (m + 1) → Plane) :
    let row (β : ReceiverLegs f) (d : SelectedPlaneShape (m := m + 1) β) :=
      selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩)
    (∀ β E, MeasurableSet E → HasSum (fun d => row β d E) (V f (m + 1) β col E)) →
    HasSum (fun z : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m + 1) β =>
      receiverAlt α p (fun γ q => if γ = z.1 then
        receiverLocal D (selectedPlaneDirections ∘ z.1) (row z.1 z.2) q else 0))
      (receiverAlt α p (fun β q =>
        receiverLocal D (selectedPlaneDirections ∘ β) (V f (m + 1) β col) q)) := by
  classical
  intro row hSet
  let F (z : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m + 1) β) :=
    receiverAlt α p (fun γ q => if γ = z.1 then
      receiverLocal D (selectedPlaneDirections ∘ z.1) (row z.1 z.2) q else 0)
  let H (β : ReceiverLegs f) :=
    receiverAlt α p (fun γ q => if γ = β then
      receiverLocal D (selectedPlaneDirections ∘ β) (V f (m + 1) β col) q else 0)
  have hF (β : ReceiverLegs f) : HasSum (fun d => F ⟨β,d⟩) (H β) := by
    simp only [F, H, receiverAlt]
    refine hasSum_sum (fun π _ => HasSum.mul_left _ (hasSum_sum (fun γ _ => ?_)))
    by_cases hγ : γ = β
    · simp only [ite_eq_left hγ]
      exact (markedLocal_hasSum_of_setwise D (selectedPlaneDirections ∘ β)
        (row β) (V f (m + 1) β col) (hSet β) _).mul_left _
    · simp only [ite_eq_right hγ, mul_zero]
      exact hasSum_zero
  change HasSum F _
  have hNorm := (summable_sigma_of_nonneg (f := fun z => ‖F z‖) (fun _ => norm_nonneg _)).mpr
    ⟨fun β => (hF β).summable.norm, Summable.of_finite⟩
  have hSum := (hasSum_fintype H).sigma_of_hasSum hF hNorm.of_norm
  convert hSum using 1
  unfold H receiverAlt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [← Finset.mul_sum]
  apply congrArg ((Equiv.Perm.sign π : ℂ) * ·)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.mul_sum]
  simp

open Classical in
/-- The local part of one grouped plane cut at its retained legs, with the source transfers in
their original order. -/
@[expose] noncomputable def routeB_allocatedCutLocal
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {m : ℕ} (q : RouteBAllocatedCut (m + 1)) (col : Fin (m + 1) → Fin 3)
    (α : Fin (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree → Bool × Bool)
    (μ : Slots (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree (m + 1) → Plane) : ℂ :=
  let K := finiteWindowGroupedCut q.2.2.1 q.2.2.2
  let p := q.2.2.1
  let keep := finiteWindowAllocationSlots q.2.1
  let dirs (i : Fin (q.1+1)) := selectedPlaneDirections ∘ (p i).2
  let V (i : Fin (q.1+1)) := U (p i).1.val (finiteWindowAllocationDegree q.2.1 i) (p i).2
    (fun l => col (keep.symm ⟨i,l⟩))
  let β (l : Fin K.degree) := let a := K.pick (.inr (.inr l)); (p a.1).2 a.2
  let A := K.coefficient (nativePositionShellGeometryP D g j) 0 dirs keep V
    (fun _ => 1) ((q.1+1 : ℕ) : ℂ)⁻¹
  receiverAlt α μ (fun γ k => if γ = β then receiverLocal D (selectedPlaneDirections ∘ β) A k else 0)

private noncomputable def occurrenceLocal
    {m f : ℕ} (hf : 0 < f) (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin (m + 1) → Fin 3)
    (α : Fin f → Bool × Bool) (μ : Slots f (m + 1) → Plane)
    (z : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m + 1) β) : ℂ :=
  let V := selectedPlaneOccurrenceRow z.2 D g j U col (.inl ⟨0,hf⟩)
  receiverAlt α μ (fun γ k => if γ = z.1 then
    receiverLocal D (selectedPlaneDirections ∘ z.1) V k else 0)

private theorem occurrenceLocal_atAllocatedCut {m : ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (col : Fin (m + 1) → Fin 3) (q : RouteBAllocatedCut (m + 1)) :
    let K := finiteWindowGroupedCut q.2.2.1 q.2.2.2
    let p := q.2.2.1
    let β (l : Fin K.degree) := let a := K.pick (.inr (.inr l)); (p a.1).2 a.2
    let d := finiteWindowRetainedShape (fun k => (p k).1.property.1)
      (fun k => (p k).1.property.2) (fun k => (p k).2) K
      (finiteWindowAllocationSlots q.2.1) (finiteWindowAllocationSlots_strictMono q.2.1)
    ∀ (π : Equiv.Perm (Fin K.degree)) (α : Fin K.degree → Bool × Bool)
        (μ : Slots K.degree (m + 1) → Plane),
      occurrenceLocal K.degree_pos D g j U col α μ
        (allocatedCutOccurrenceEquiv_atDegree (m + 1) K.degree K.degree_pos ⟨⟨q,rfl⟩,π⟩) =
      receiverAlt α μ (fun γ k => if γ = β ∘ π then
        let V := selectedPlaneOccurrenceRow (d π) D g j U col (.inl ⟨0,K.degree_pos⟩)
        receiverLocal D (selectedPlaneDirections ∘ γ) V k else 0) := by
  classical
  intro K p β d π α μ
  refine (congrArg (occurrenceLocal K.degree_pos D g j U col α μ)
    (allocatedCutOccurrenceEquiv_atDegree_apply q π)).trans ?_
  let V := selectedPlaneOccurrenceRow (d π) D g j U col (.inl ⟨0,K.degree_pos⟩)
  change receiverAlt α μ (fun γ k => if γ = β ∘ π then
    receiverLocal D (selectedPlaneDirections ∘ (β ∘ π)) V k else 0) = _
  apply congrArg (receiverAlt α μ)
  funext γ k
  by_cases hγ : γ = β ∘ π
  · subst γ
    rfl
  · simp only [ite_eq_right hγ]

private theorem groupedLocal_hasSum_of_occurrenceRead {m f : ℕ} (hf : 0 < f)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (col : Fin (m + 1) → Fin 3) (α : Fin f → Bool × Bool)
    (μ : Slots f (m + 1) → Plane) (hμ : ∑ a, μ a = 0) {v : ℂ}
    (h : HasSum (occurrenceLocal hf D g j U col α μ) v)
    (hCut : ∀ q : RouteBAllocatedCut (m + 1),
      let K := finiteWindowGroupedCut q.2.2.1 q.2.2.2
      ∀ (a : Fin K.degree → Bool × Bool) (p : Slots K.degree (m + 1) → Plane),
      (∑ k, p k) = 0 →
      (∑ π : Equiv.Perm (Fin K.degree), occurrenceLocal K.degree_pos D g j U col a p
        (allocatedCutOccurrenceEquiv_atDegree (m + 1) K.degree K.degree_pos ⟨⟨q,rfl⟩,π⟩)) =
        routeB_allocatedCutLocal D g j U q col a p) :
    HasSum (fun q : AllocatedCutAtDegree (m + 1) f =>
      routeB_allocatedCutLocal D g j U q.val col
        (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
        (cast (congrArg (fun n => Slots n (m + 1) → Plane) q.property.symm) μ)) v := by
  let e := allocatedCutOccurrenceEquiv_atDegree (m + 1) f hf
  have hGrouped := hasSum_grouped_of_equiv e (occurrenceLocal hf D g j U col α μ) h
  refine hGrouped.congr_fun ?_
  clear h hGrouped
  intro q
  dsimp only [e]
  clear e
  obtain ⟨q,hq⟩ := q
  change (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree = f at hq
  subst f
  simpa only [cast_eq] using (hCut q α μ hμ).symm

/-- At fixed field and positive source degree, the local part of the generated state's signed
setwise reads is the signed sum over the original grouped cuts of their local parts. -/
theorem routeB_generatedMarked_local_hasSum_conservedCuts_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {m f : ℕ} (hf : 0 < f) (U V : SelectedPlaneWords) (col : Fin (m + 1) → Fin 3)
        (α : Fin f → Bool × Bool) (μ : Slots f (m + 1) → Plane),
      (∑ a, μ a) = 0 →
      let row (β : ReceiverLegs f) (d : SelectedPlaneShape (m := m + 1) β) :=
        selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩)
      (∀ n l β c, 0 < n → Even n → l ≤ m + 1 →
        (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n l β c).variation) < ⊤) →
      (∀ β E, MeasurableSet E → HasSum (fun d => row β d E) (V f (m + 1) β col E)) →
      HasSum (fun q : {q : RouteBAllocatedCut (m + 1) //
          (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree = f} =>
        routeB_allocatedCutLocal D g j U q.val col
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n (m + 1) → Plane) q.property.symm) μ))
        (receiverAlt α μ (fun β q =>
          receiverLocal D (selectedPlaneDirections ∘ β) (V f (m + 1) β col) q)) := by
  obtain ⟨κ₀,hκ₀,H⟩ := routeB_markedOccurrence_local_eq_cut_of_inputMass P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ hκ hCap D R hz m f hf U V col α μ hμ row hIn hSet
  have h := markedOccurrenceLocal_hasSum hf D g j U V col α μ hSet
  refine groupedLocal_hasSum_of_occurrenceRead hf D g j U col α μ hμ h ?_
  clear hSet h row
  intro q K a p hp
  let w := q.2.2.1
  have hInput (k : Fin (q.1 + 1)) :
      let keep := finiteWindowAllocationSlots q.2.1
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U (w k).1.val
        (finiteWindowAllocationDegree q.2.1 k) (w k).2 (fun l => col (keep.symm ⟨k,l⟩))).variation) < ⊤ := by
    intro keep
    apply hIn _ _ _ _ (w k).1.property.2 (w k).1.property.1
    exact (Fintype.card_subtype_le (fun l => q.2.1 l = k)).trans_eq (Fintype.card_fin _)
  have hComparison := H i g j κ hκ hCap hz (fun k => (w k).1.property.1)
    (fun k => (w k).1.property.2) (fun k => (w k).2) K (finiteWindowAllocationSlots q.2.1)
    (finiteWindowAllocationSlots_strictMono q.2.1) U col a p hInput
  change _ = routeB_allocatedCutLocal D g j U q col a p at hComparison
  refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) hComparison
  exact occurrenceLocal_atAllocatedCut D g j U col q π a p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
