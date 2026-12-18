-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ObservationLimits

/-! # The signed production series below the first field contraction degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Item5AddressFamily

private theorem bind_select_eq {I : Type} (Z : Item5Cutoff → Finset I)
    (A : I → Item5AddressFamily) (F G : Item5Cutoff) (hZ : Z F = Z G)
    (hA : ∀ i ∈ Z F, (A i).select F = (A i).select G) :
    (Item5AddressFamily.bind Z A).select F = (Item5AddressFamily.bind Z A).select G := by
  ext v
  have hm (K : Item5Cutoff) :
      v ∈ (Item5AddressFamily.bind Z A).select K ↔ v.1 ∈ Z K ∧ v.2 ∈ (A v.1).select K :=
    Finset.mem_sigma
  rw [hm F, hm G]
  constructor
  · rintro ⟨hi, hv⟩
    exact ⟨hZ ▸ hi, hA v.1 hi ▸ hv⟩
  · rintro ⟨hi, hv⟩
    have hi' : v.1 ∈ Z F := hZ.symm ▸ hi
    exact ⟨hi', (hA v.1 hi').symm ▸ hv⟩

private theorem fieldColor_isEmpty {n : ℕ} (hn : n < 2) : IsEmpty (Item5FieldColor n) :=
  ⟨fun d => (not_le_of_gt hn) (d.external_eq ▸ d.datum.nonconstant)⟩

private theorem exteriorProbe_degree (D : KernelChart) (s : Item5RemainderSlot)
    (π : Equiv.Perm (Fin s.degree)) : (s.exteriorProbe D π).slot.degree = s.degree := by
  rcases s with ⟨e, n, l, x⟩
  cases e with
  | nil => cases n <;> rfl
  | cons => rfl

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem addressField_select_eq_of_degree_lt_two (X : Item5PrimitivePrefix D)
    (j : ℕ) (s : Item5RemainderSlot) (hn : s.degree < 2)
    (old : Item5RemainderSlot → Item5AddressFamily) (F G : Item5Cutoff)
    (hold : (old s).select F = (old s).select G) :
    (X.addressField j s old).select F = (X.addressField j s old).select G := by
  unfold addressField
  refine bind_select_eq _ _ F G rfl ?_
  intro b _
  cases b
  · unfold Item5CarryPart.addressFamily
    refine bind_select_eq _ _ F G rfl ?_
    rintro (i | i) _
    · exact hold
    · let L := Item5AddressFamily.single
        ((Item5CenteredState.localState D).prepared (fun i : Fin (j + 1) => X.history i.val)
          (X.source j) s.word s.degree s.legs s.positions)
      let tag : Prop := s.word = [] ∧ j ≠ 0
      change (if s.word = [] ∧ j ≠ 0 then L.atOrdinaryEndpoint (some j) else L).select F =
        (if s.word = [] ∧ j ≠ 0 then L.atOrdinaryEndpoint (some j) else L).select G
      by_cases h : tag
      · rw [ite_eq_left (show s.word = [] ∧ j ≠ 0 from h)]
        rfl
      · rw [ite_eq_right (show ¬ (s.word = [] ∧ j ≠ 0) from h)]
        rfl
  · unfold addressFieldRows
    refine bind_select_eq _ _ F G rfl ?_
    intro π _
    have fieldColorsEmpty : IsEmpty (Item5FieldColor (s.exteriorProbe D π).slot.degree) :=
      fieldColor_isEmpty ((exteriorProbe_degree D s π).symm ▸ hn)
    apply Finset.ext
    intro v
    exact (@isEmptyElim _ fieldColorsEmpty (fun _ => False) v.1.1).elim

private theorem addressFieldChange_select_eq_of_degree_lt_two (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (s : Item5RemainderSlot) (hn : s.degree < 2)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (F G : Item5Cutoff)
    (hold : (old s).select F = (old s).select G)
    (hmarked : (marked s).select F = (marked s).select G) :
    (X.addressFieldChange Y j s old new marked).select F =
      (X.addressFieldChange Y j s old new marked).select G := by
  unfold addressFieldChange
  refine bind_select_eq _ _ F G rfl ?_
  intro b _
  cases b
  · unfold Item5CarryMark.addressFamily
    refine bind_select_eq _ _ F G rfl ?_
    rintro (_ | (_ | _)) _
    · exact hmarked
    · exact hold
    · rfl
  · unfold addressFieldMarks
    refine bind_select_eq _ _ F G rfl ?_
    intro π _
    have fieldColorsEmpty : IsEmpty (Item5FieldColor (s.exteriorProbe D π).slot.degree) :=
      fieldColor_isEmpty ((exteriorProbe_degree D s π).symm ▸ hn)
    apply Finset.ext
    intro v
    exact (@isEmptyElim _ fieldColorsEmpty (fun _ => False) v.1.1).elim

private theorem sourcedProbeWindow_of_degree_lt_two (F : Item5Cutoff) (j : ℕ)
    (e : PosWord) {n : ℕ} (hn : n < 2) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (Item5RemainderSlot.mk (e.1 :: e.2) n l x).probeWindow F.1 j = {Sum.inl ()} := by
  unfold Item5RemainderSlot.probeWindow Item5SourceTrimAddress.window
  exact ite_eq_right (fun h => (ne_of_lt hn) h.2)

/-- Below degree two the sourced carry has the same finite selection
on every cutoff. Its Wick component has no field colors. -/
theorem addressRemainder_select_eq_of_degree_lt_two (X : Item5PrimitivePrefix D)
    (j : ℕ) (e : PosWord) {n : ℕ} (hn : n < 2) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (F G : Item5Cutoff) :
    (X.addressRemainder j ⟨e.1 :: e.2, n, l, x⟩).select F =
      (X.addressRemainder j ⟨e.1 :: e.2, n, l, x⟩).select G := by
  let s : Item5RemainderSlot := ⟨e.1 :: e.2, n, l, x⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [addressRemainder]
    have hF : s.probeWindow F.1 j = {Sum.inl ()} :=
      sourcedProbeWindow_of_degree_lt_two F j e hn l x
    have hG : s.probeWindow G.1 j = {Sum.inl ()} :=
      sourcedProbeWindow_of_degree_lt_two G j e hn l x
    refine bind_select_eq _ _ F G (hF.trans hG.symm) ?_
    intro i hi
    rw [hF, Finset.mem_singleton] at hi
    subst i
    exact X.addressField_select_eq_of_degree_lt_two j s hn (X.addressRemainder j) F G ih

/-- The marked carry below degree two has cutoff-independent selection
as well, including the ratio and local mark indices. -/
theorem addressRemainderChange_select_eq_of_degree_lt_two (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (e : PosWord) {n : ℕ} (hn : n < 2) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (F G : Item5Cutoff) :
    (X.addressRemainderChange Y j ⟨e.1 :: e.2, n, l, x⟩).select F =
      (X.addressRemainderChange Y j ⟨e.1 :: e.2, n, l, x⟩).select G := by
  let s : Item5RemainderSlot := ⟨e.1 :: e.2, n, l, x⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [addressRemainderChange]
    have hF : s.probeWindow F.1 j = {Sum.inl ()} :=
      sourcedProbeWindow_of_degree_lt_two F j e hn l x
    have hG : s.probeWindow G.1 j = {Sum.inl ()} :=
      sourcedProbeWindow_of_degree_lt_two G j e hn l x
    refine bind_select_eq _ _ F G (hF.trans hG.symm) ?_
    intro i hi
    rw [hF, Finset.mem_singleton] at hi
    subst i
    exact X.addressFieldChange_select_eq_of_degree_lt_two Y j s hn
      (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) F G
      (X.addressRemainder_select_eq_of_degree_lt_two j e hn l x F G) ih

end Item5PrimitivePrefix

namespace Item5Observation

/-- The original chronological addresses sum to the production sourced
remainder difference in degrees zero and one. This uses the fixed
selection of the actual carry on the common exhaustion. -/
theorem hasSum_remainder_of_degree_lt_two {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {n : ℕ} (hn : n < 2) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let o := Item5Observation.remainder e n l x
    let A := addressChronological X Y j o
    HasSum (fun i : A.Supported => A.coefficient i.val) (production Y j o - production X j o) := by
  intro o A
  have hselect (F G : Item5Cutoff) : A.select F = A.select G := by
    unfold A addressChronological
    refine bind_select_eq _ _ F G rfl ?_
    intro i _
    cases i <;> exact Item5PrimitivePrefix.addressRemainderChange_select_eq_of_degree_lt_two
      _ _ (j + 1) e hn l x F G
  apply hasSum_chronological_of_sideLimits X Y hValid j o
    (C := ∑ i ∈ A.select Item5Cutoff.empty, ‖A.coefficient i‖)
  · intro F
    change (∑ i ∈ A.select F, ‖A.coefficient i‖) ≤
      ∑ i ∈ A.select Item5Cutoff.empty, ‖A.coefficient i‖
    rw [hselect F Item5Cutoff.empty]
  · have h (F : Item5Cutoff) := finiteRemainder_eq_production_of_degree_lt_two X F j e hn l x
    simpa only [o, h] using
      (tendsto_const_nhds (x := production X j o) (f := Item5Cutoff.exhaustion))
  · have h (F : Item5Cutoff) := finiteRemainder_eq_production_of_degree_lt_two Y F j e hn l x
    simpa only [o, h] using
      (tendsto_const_nhds (x := production Y j o) (f := Item5Cutoff.exhaustion))

end Item5Observation

end TiltedIsing.Impl.RG.Packet3
