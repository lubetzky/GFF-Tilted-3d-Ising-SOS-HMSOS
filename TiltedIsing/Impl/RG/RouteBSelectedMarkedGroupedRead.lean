-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedMarkedOccurrenceCut
public import TiltedIsing.Impl.RG.RouteBSelectedMarkedOccurrenceIndex

/-! # The generated marked receiver as a signed sum of grouped cuts -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private abbrev AllocatedCutAtDegree (m f : ℕ) :=
  {q : RouteBAllocatedCut m // (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree = f}

private def fixedOccurrenceEquiv (m f : ℕ) (hf : 0 < f) :
    {o : Packet9RouteBPositiveOccurrence m // o.1.val = f} ≃
      (Σ β : ReceiverLegs f, SelectedPlaneShape (m := m) β) where
  toFun := by
    rintro ⟨⟨⟨n,_⟩,β,d⟩,h⟩
    change n = f at h
    subst n
    exact ⟨β,d⟩
  invFun o := ⟨⟨⟨f,hf⟩,o.1,o.2⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨⟨n,_⟩,β,d⟩,h⟩
    change n = f at h
    subst n
    rfl
  right_inv := fun ⟨_,_⟩ => rfl

private noncomputable def allocatedCutOccurrenceEquiv_atDegree (m f : ℕ) (hf : 0 < f) :
    (Σ q : AllocatedCutAtDegree m f,
      Equiv.Perm (Fin (finiteWindowGroupedCut q.val.2.2.1 q.val.2.2.2).degree)) ≃
    (Σ β : ReceiverLegs f, SelectedPlaneShape (m := m) β) :=
  (Equiv.subtypeSigmaEquiv (fun q : RouteBAllocatedCut m =>
    Equiv.Perm (Fin (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree))
    (fun q => (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree = f)).symm.trans <|
    (Equiv.subtypeEquiv (routeB_allocatedCutOccurrenceEquiv m) (fun x => by
      rcases x with ⟨q,π⟩
      rw [routeB_allocatedCutOccurrenceEquiv_apply q π])).trans (fixedOccurrenceEquiv m f hf)

private theorem allocatedCutOccurrenceEquiv_atDegree_apply {m : ℕ}
    (q : RouteBAllocatedCut m)
    (π : Equiv.Perm (Fin (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree)) :
    let K := finiteWindowGroupedCut q.2.2.1 q.2.2.2
    let p := q.2.2.1
    allocatedCutOccurrenceEquiv_atDegree m K.degree K.degree_pos ⟨⟨q,rfl⟩,π⟩ =
      ⟨_, finiteWindowRetainedShape
        (fun i => (p i).1.property.1) (fun i => (p i).1.property.2) (fun i => (p i).2) K
        (finiteWindowAllocationSlots q.2.1) (finiteWindowAllocationSlots_strictMono q.2.1) π⟩ := by
  intro K p
  let o : Packet9RouteBPositiveOccurrence m := ⟨⟨K.degree,K.degree_pos⟩, _,
    finiteWindowRetainedShape (fun i => (p i).1.property.1) (fun i => (p i).1.property.2)
      (fun i => (p i).2) K (finiteWindowAllocationSlots q.2.1)
      (finiteWindowAllocationSlots_strictMono q.2.1) π⟩
  have h := routeB_allocatedCutOccurrenceEquiv_apply q π
  have hDegree : (routeB_allocatedCutOccurrenceEquiv m ⟨q,π⟩).1.val = K.degree :=
    congrArg (fun x : Packet9RouteBPositiveOccurrence m => x.1.val) h
  have hSub : (⟨routeB_allocatedCutOccurrenceEquiv m ⟨q,π⟩,hDegree⟩ :
      {o : Packet9RouteBPositiveOccurrence m // o.1.val = K.degree}) = ⟨o,rfl⟩ := Subtype.ext h
  exact congrArg (fixedOccurrenceEquiv m K.degree K.degree_pos) hSub

/-- The exterior Taylor remainder of one grouped plane cut with its
source transfers in their original order. -/
@[expose] noncomputable def routeB_allocatedCutRemainder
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
  receiverAlt α μ (fun γ k => if γ = β then receiverLeaf D A (selectedPlaneDirections ∘ β) k -
    receiverLocal D (selectedPlaneDirections ∘ β) A k else 0)

private noncomputable def occurrenceRemainder
    {m f : ℕ} (hf : 0 < f) (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin (m + 1) → Fin 3)
    (α : Fin f → Bool × Bool) (μ : Slots f (m + 1) → Plane)
    (z : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m + 1) β) : ℂ :=
  let V := selectedPlaneOccurrenceRow z.2 D g j U col (.inl ⟨0,hf⟩)
  receiverAlt α μ (fun γ k => if γ = z.1 then receiverLeaf D V (selectedPlaneDirections ∘ z.1) k -
    receiverLocal D (selectedPlaneDirections ∘ z.1) V k else 0)

private theorem occurrenceRemainder_atAllocatedCut {m : ℕ}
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
      occurrenceRemainder K.degree_pos D g j U col α μ
        (allocatedCutOccurrenceEquiv_atDegree (m + 1) K.degree K.degree_pos ⟨⟨q,rfl⟩,π⟩) =
      receiverAlt α μ (fun γ k => if γ = β ∘ π then
        let V := selectedPlaneOccurrenceRow (d π) D g j U col (.inl ⟨0,K.degree_pos⟩)
        receiverLeaf D V (selectedPlaneDirections ∘ γ) k -
          receiverLocal D (selectedPlaneDirections ∘ γ) V k else 0) := by
  classical
  intro K p β d π α μ
  refine (congrArg (occurrenceRemainder K.degree_pos D g j U col α μ)
    (allocatedCutOccurrenceEquiv_atDegree_apply q π)).trans ?_
  let V := selectedPlaneOccurrenceRow (d π) D g j U col (.inl ⟨0,K.degree_pos⟩)
  change receiverAlt α μ (fun γ k => if γ = β ∘ π then
    receiverLeaf D V (selectedPlaneDirections ∘ (β ∘ π)) k -
      receiverLocal D (selectedPlaneDirections ∘ (β ∘ π)) V k else 0) = _
  apply congrArg (receiverAlt α μ)
  funext γ k
  by_cases hγ : γ = β ∘ π
  · subst γ
    rfl
  · simp only [ite_eq_right hγ]

private theorem hasSum_grouped_of_equiv {C O : Type*} {P : C → Type*} [∀ c, Fintype (P c)]
    (e : (Σ c, P c) ≃ O) (read : O → ℂ) {v : ℂ} (h : HasSum read v) :
    HasSum (fun c => ∑ p : P c, read (e ⟨c,p⟩)) v := by
  have hOcc : HasSum (read ∘ e) v := e.hasSum_iff.mpr h
  exact hOcc.sigma (fun c => hasSum_fintype (fun p : P c => read (e ⟨c,p⟩)))

private theorem groupedRead_hasSum_of_occurrenceRead {m f : ℕ} (hf : 0 < f)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (col : Fin (m + 1) → Fin 3) (α : Fin f → Bool × Bool)
    (μ : Slots f (m + 1) → Plane) (hμ : ∑ a, μ a = 0) {v : ℂ}
    (h : HasSum (occurrenceRemainder hf D g j U col α μ) v)
    (hCut : ∀ q : RouteBAllocatedCut (m + 1),
      let K := finiteWindowGroupedCut q.2.2.1 q.2.2.2
      ∀ (a : Fin K.degree → Bool × Bool) (p : Slots K.degree (m + 1) → Plane),
      (∑ k, p k) = 0 →
      (∑ π : Equiv.Perm (Fin K.degree), occurrenceRemainder K.degree_pos D g j U col a p
        (allocatedCutOccurrenceEquiv_atDegree (m + 1) K.degree K.degree_pos ⟨⟨q,rfl⟩,π⟩)) =
        routeB_allocatedCutRemainder D g j U q col a p) :
    HasSum (fun q : AllocatedCutAtDegree (m + 1) f =>
      routeB_allocatedCutRemainder D g j U q.val col
        (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
        (cast (congrArg (fun n => Slots n (m + 1) → Plane) q.property.symm) μ)) v := by
  let e := allocatedCutOccurrenceEquiv_atDegree (m + 1) f hf
  have hGrouped := hasSum_grouped_of_equiv e (occurrenceRemainder hf D g j U col α μ) h
  refine hGrouped.congr_fun ?_
  clear h hGrouped
  intro q
  dsimp only [e]
  clear e
  obtain ⟨q,hq⟩ := q
  change (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree = f at hq
  subst f
  simpa only [cast_eq] using (hCut q α μ hμ).symm

/-- At fixed field and positive source degree, the generated state's
signed setwise reads give a signed sum over the original grouped cuts
with their ordered source allocations. -/
theorem routeB_generatedMarked_hasSum_conservedCuts_of_inputMass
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
      (∀ β, (∑' d, (row β d).variation univ) < ⊤) →
      (∀ β E, MeasurableSet E → HasSum (fun d => row β d E) (V f (m + 1) β col E)) →
      HasSum (fun q : {q : RouteBAllocatedCut (m + 1) //
          (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree = f} =>
        routeB_allocatedCutRemainder D g j U q.val col
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n (m + 1) → Plane) q.property.symm) μ))
        (receiverAlt α μ (fun β q =>
          receiverLeaf D (V f (m + 1) β col) (selectedPlaneDirections ∘ β) q -
            receiverLocal D (selectedPlaneDirections ∘ β) (V f (m + 1) β col) q)) := by
  obtain ⟨κ₀,hκ₀,H⟩ := routeB_markedOccurrence_remainder_eq_cut_of_inputMass P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ hκ hCap D R hz m f hf U V col α μ hμ row hIn hOut hSet
  have h := routeB_markedExteriorRemainder_hasSum_of_occurrenceRows hf D g j U V col α μ hOut hSet
  refine groupedRead_hasSum_of_occurrenceRead hf D g j U col α μ hμ h ?_
  clear hOut hSet h row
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
    (finiteWindowAllocationSlots_strictMono q.2.1) U col a p hp hInput
  change _ = routeB_allocatedCutRemainder D g j U q col a p at hComparison
  refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) hComparison
  exact occurrenceRemainder_atAllocatedCut D g j U col q π a p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
