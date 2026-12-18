-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors

/-! # Source envelopes on the allocated child requests -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

variable {D : KernelChart} {j r q n : ℕ}

namespace Item5CenteredState

private theorem childPart_local_regular (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord) (he : e ≠ [])
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt) :
    let l := fun k => (z ((a.words i).get k)).1
    let x := fun k => (z ((a.words i).get k)).2
    (localState D).childPart H Γ e .regular a mask i z (.inr ()) =
      if mask i l then (localState D).prepared H Γ e (a.words i).length l x else 0 := by
  classical
  simp [childPart, component, he, item5CenteredChild]

/-- The original color mask and the selected regular component preserve
the local source envelope. Empty words and displaced ordinary local
components depend on the unchanged ordinary history. -/
theorem enorm_childPart_local_le_of_sourceDomination (H : Hist j)
    {Γ G : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ}
    (h : ∀ e v w, ‖Γ e v w‖ ≤ ‖G e v w‖)
    (e : SourceWord) (c : Item5InputComponent)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt) :
    ‖(localState D).childPart H Γ e c a mask i z (.inr ())‖ₑ ≤
      ‖(localState D).childPart H G e c a mask i z (.inr ())‖ₑ := by
  classical
  cases c with
  | regular =>
    by_cases he : e = []
    · subst e
      exact le_rfl
    · simp only [childPart_local_regular _ _ _ he]
      split_ifs
      · exact enorm_prepared_localState_le_of_sourceDomination (D := D) H h
          ⟨e, (a.words i).length, fun k => (z ((a.words i).get k)).1, fun k => (z ((a.words i).get k)).2⟩
      · exact le_rfl
  | mass _ | oldSlope _ _ | kinetic _ _ | quartic => exact le_rfl

/-- The same estimate holds for the signed difference on a single
selected local child occurrence of the chronological telescope. -/
theorem enorm_childPart_local_sub_le_of_sourceDomination (H H' : Hist j)
    {Γ Γ' G G' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ}
    (h : Item5SourceLocalDomination Γ Γ' G G')
    (e : SourceWord) (c : Item5InputComponent)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt) :
    ‖(localState D).childPart H' Γ' e c a mask i z (.inr ()) -
      (localState D).childPart H Γ e c a mask i z (.inr ())‖ₑ ≤
    ‖(localState D).childPart H' G' e c a mask i z (.inr ()) -
      (localState D).childPart H G e c a mask i z (.inr ())‖ₑ := by
  classical
  cases c with
  | regular =>
    by_cases he : e = []
    · subst e
      exact le_rfl
    · simp only [childPart_local_regular _ _ _ he]
      split_ifs
      · exact enorm_prepared_localState_sub_le_of_sourceDomination (D := D) H H' h
          ⟨e, (a.words i).length, fun k => (z ((a.words i).get k)).1, fun k => (z ((a.words i).get k)).2⟩
      · exact le_rfl
  | mass _ | oldSlope _ _ | kinetic _ _ | quartic => exact le_rfl

end Item5CenteredState

namespace Item5ChildRequest

private noncomputable def localTerm_dominated {A B C A' B' C' : Item5RemainderSlot → Item5AddressFamily}
    (site : Option ℕ) {z w : ℂ} (h : ‖z‖ₑ ≤ ‖w‖ₑ) :
    Item5AddressFamily.Dominated (addressFamily A B C site (.localTerm z))
      (addressFamily A' B' C' site (.localTerm w)) := by
  cases site with
  | none => exact .single h
  | some j => exact (Item5AddressFamily.Dominated.single h).atOrdinaryEndpoint (some j)

private noncomputable def addressList_two {A B C A' B' C' : Item5RemainderSlot → Item5AddressFamily}
    (site : Option ℕ) (u v u' v' : Item5ChildRequest)
    (hu : Item5AddressFamily.Dominated (addressFamily A B C site u) (addressFamily A' B' C' site u'))
    (hv : Item5AddressFamily.Dominated (addressFamily A B C site v) (addressFamily A' B' C' site v')) :
    Item5AddressFamily.Dominated (addressList A B C site [u, v])
      (addressList A' B' C' site [u', v']) := by
  refine Item5AddressFamily.Dominated.bind _ ?_
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hu
  · exact Fin.cases hv (fun k => k.elim0) i

private noncomputable def addressList_three {A B C A' B' C' : Item5RemainderSlot → Item5AddressFamily}
    (site : Option ℕ) (u v w u' v' w' : Item5ChildRequest)
    (hu : Item5AddressFamily.Dominated (addressFamily A B C site u) (addressFamily A' B' C' site u'))
    (hv : Item5AddressFamily.Dominated (addressFamily A B C site v) (addressFamily A' B' C' site v'))
    (hw : Item5AddressFamily.Dominated (addressFamily A B C site w) (addressFamily A' B' C' site w')) :
    Item5AddressFamily.Dominated (addressList A B C site [u, v, w])
      (addressList A' B' C' site [u', v', w']) := by
  refine Item5AddressFamily.Dominated.bind _ ?_
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hu
  · exact Fin.cases hv (fun k => Fin.cases hw (fun p => p.elim0) k) i

end Item5ChildRequest

section Wick

variable {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

open Item5ChildRequest in
private noncomputable def Item5CenteredUnmarkedAddress.requests_dominated
    (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    {Γ G : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ} (h : ∀ e v w, ‖Γ e v w‖ ≤ ‖G e v w‖)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) (site : Option ℕ)
    {A B : Item5RemainderSlot → Item5AddressFamily}
    (hA : ∀ s, Item5AddressFamily.Dominated (A s) (B s)) :
    Item5AddressFamily.Dominated
      (addressList A (fun _ => .single 0) (fun _ => .single 0) site
        (addr.childRequests (D := D) H Γ mask l x i))
      (addressList B (fun _ => .single 0) (fun _ => .single 0) site
        (addr.childRequests (D := D) H G mask l x i)) := by
  unfold Item5CenteredUnmarkedAddress.childRequests
  dsimp only
  apply addressList_two
  · exact localTerm_dominated site
      (Item5CenteredState.enorm_childPart_local_le_of_sourceDomination (D := D) H h _ _ _ _ _ _)
  · cases site <;> exact (hA (addr.childSlot l x i)).scale _

open Item5ChildRequest in
private noncomputable def Item5CenteredAddress.requests_dominated
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    {Γ Γ' G G' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ} (h : Item5SourceLocalDomination Γ Γ' G G')
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) (site : Option ℕ)
    {A B C A' B' C' : Item5RemainderSlot → Item5AddressFamily}
    (hA : ∀ s, Item5AddressFamily.Dominated (A s) (A' s))
    (hB : ∀ s, Item5AddressFamily.Dominated (B s) (B' s))
    (hC : ∀ s, Item5AddressFamily.Dominated (C s) (C' s)) :
    Item5AddressFamily.Dominated
      (addressList A B C site (addr.childRequests (D := D) H H' Γ Γ' mask l x i))
      (addressList A' B' C' site (addr.childRequests (D := D) H H' G G' mask l x i)) := by
  have ho := Item5CenteredState.enorm_childPart_local_le_of_sourceDomination (D := D)
    H h.old (addr.childSlot l x i).word (addr.2.2.2.1 i (Finset.mem_univ i)) a mask i
    (jetKernelOneStepOccurrences addr.2.2.1 l x)
  have hn := Item5CenteredState.enorm_childPart_local_le_of_sourceDomination (D := D)
    H' h.new (addr.childSlot l x i).word (addr.2.2.2.1 i (Finset.mem_univ i)) a mask i
    (jetKernelOneStepOccurrences addr.2.2.1 l x)
  have hm := Item5CenteredState.enorm_childPart_local_sub_le_of_sourceDomination (D := D)
    H H' h (addr.childSlot l x i).word (addr.2.2.2.1 i (Finset.mem_univ i)) a mask i
    (jetKernelOneStepOccurrences addr.2.2.1 l x)
  cases hmark : addr.2.2.2.2 with
  | inl k =>
    by_cases hki : i = k
    · subst k
      simp only [Item5CenteredAddress.childRequests, hmark, ite_true]
      refine addressList_three site _ _ _ _ _ _ (localTerm_dominated site hm) ?_ ?_
      · cases site <;> exact (hA (addr.childSlot l x i)).scale _
      · cases site <;> exact (hC (addr.childSlot l x i)).scale _
    · by_cases hlt : i < k
      · simp only [Item5CenteredAddress.childRequests, hmark, hki, hlt, ite_false, ite_true]
        refine addressList_two site _ _ _ _ (localTerm_dominated site hn) ?_
        cases site <;> exact (hB (addr.childSlot l x i)).scale _
      · simp only [Item5CenteredAddress.childRequests, hmark, hki, hlt, ite_false]
        refine addressList_two site _ _ _ _ (localTerm_dominated site ho) ?_
        cases site <;> exact (hA (addr.childSlot l x i)).scale _
  | inr k =>
    simp only [Item5CenteredAddress.childRequests, hmark]
    refine addressList_two site _ _ _ _ (localTerm_dominated site hn) ?_
    cases site <;> exact (hB (addr.childSlot l x i)).scale _

/-- Keep the original Wick fiber and change only the source amplitudes
at the unchanged child requests. -/
noncomputable def Item5CenteredUnmarkedAddress.addressChildren_dominated_of_sourceDomination
    (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    {Γ G : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ} (h : ∀ e v w, ‖Γ e v w‖ ≤ ‖G e v w‖)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {A B : Item5RemainderSlot → Item5AddressFamily}
    (hA : ∀ s, Item5AddressFamily.Dominated (A s) (B s)) :
    Item5AddressFamily.Dominated
      (addr.addressChildren (D := D) H Γ mask g l x A)
      (addr.addressChildren (D := D) H G mask g l x B) := by
  unfold Item5CenteredUnmarkedAddress.addressChildren
  rw [addr.wickFactor_eq_of_replaceSource (D := D) H Γ G mask g l x]
  exact (((Item5AddressFamily.Dominated.product fun i =>
    addr.requests_dominated H h mask l x i _ hA).scale _).withWickLinks _)

/-- The marked and untouched child comparisons combine on the exact
complete Wick row with the original tags and link positions. -/
noncomputable def Item5CenteredAddress.addressChildren_dominated_of_sourceDomination
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    {Γ Γ' G G' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ} (h : Item5SourceLocalDomination Γ Γ' G G')
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {A B C A' B' C' : Item5RemainderSlot → Item5AddressFamily}
    (hA : ∀ s, Item5AddressFamily.Dominated (A s) (A' s))
    (hB : ∀ s, Item5AddressFamily.Dominated (B s) (B' s))
    (hC : ∀ s, Item5AddressFamily.Dominated (C s) (C' s)) :
    Item5AddressFamily.Dominated
      (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x A B C)
      (addr.addressChildren (D := D) H H' G G' mask g g' l x A' B' C') := by
  unfold Item5CenteredAddress.addressChildren
  rw [addr.wickFactor_eq_of_replaceSource (D := D) H H' Γ Γ' G G' mask g g' l x]
  exact (((Item5AddressFamily.Dominated.product fun i =>
    addr.requests_dominated H H' h mask l x i _ hA hB hC).scale _).withWickLinks _)

end Wick

end TiltedIsing.Impl.RG.Packet3
