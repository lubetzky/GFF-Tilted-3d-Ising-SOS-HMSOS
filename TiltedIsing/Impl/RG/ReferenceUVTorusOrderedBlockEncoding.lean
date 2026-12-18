-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockSlots
public import TiltedIsing.Impl.RG.ReferenceUVBlockLabelCount
public import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic

/-! # Encoding the actual occupied block families by their label owners -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- An occupied family in the finite shell expansion uses every
coupling and source label exactly once. -/
@[expose] def referenceUV_fullIncomingFamily {V : Type*} [Fintype V] {B : ℕ}
    (S : Finset (ReferenceUVIncomingBlock V B)) : Prop :=
  referenceUV_labelIndex (Finset.univ : Finset V) =
    referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S)

/-- An ordering of the distinct blocks of the actual shell family. -/
abbrev ReferenceUVOrderedIncomingFamilies (V : Type*) [Fintype V] (B b : ℕ) :=
  Σ S : {S : Finset (ReferenceUVIncomingBlock V B) // referenceUV_fullIncomingFamily S},
    Fin b ≃ S.val

private theorem incomingOwner_exists {V : Type*} [Fintype V] {B : ℕ}
    (S : {S : Finset (ReferenceUVIncomingBlock V B) // referenceUV_fullIncomingFamily S})
    (l : V) : ∃ i : S.val, ∀ a : S.val, l ∈ a.val.1.val ↔ a = i := by
  classical
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp
    (referenceUV_incomingBlocks_filter_card_eq_one S.val S.property l)
  have hiS : i ∈ S.val := Finset.filter_subset _ _ (by rw [hi]; exact Finset.mem_singleton_self _)
  refine ⟨⟨i,hiS⟩, fun a => ?_⟩
  rw [Subtype.ext_iff, ← Finset.mem_singleton, ← hi, Finset.mem_filter, and_iff_right a.property]

/-- The owner of a bare label in the ordered compatible block family. -/
noncomputable def referenceUV_orderedIncomingOwner {V : Type*} [Fintype V] {B b : ℕ}
    (z : ReferenceUVOrderedIncomingFamilies V B b) (l : V) : Fin b :=
  z.2.symm (incomingOwner_exists z.1 l).choose

/-- The owner map reads exactly the finite sets of bare labels of the
shell's block families. -/
theorem referenceUV_orderedIncomingOwner_eq_iff {V : Type*} [Fintype V] {B b : ℕ}
    (z : ReferenceUVOrderedIncomingFamilies V B b) (l : V) (i : Fin b) :
    referenceUV_orderedIncomingOwner z l = i ↔ l ∈ (z.2 i).val.1.val := by
  unfold referenceUV_orderedIncomingOwner
  rw [Equiv.symm_apply_eq]
  rw [eq_comm]
  exact ((incomingOwner_exists z.1 l).choose_spec (z.2 i)).symm

theorem referenceUV_orderedIncomingOwner_surjective {V : Type*} [Fintype V] {B b : ℕ}
    (z : ReferenceUVOrderedIncomingFamilies V B b) :
    Function.Surjective (referenceUV_orderedIncomingOwner z) := by
  intro i
  have h : ((z.2 i).val.1.val).Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    simpa [referenceUV_occupiedLabelSets] using (z.2 i).val.1.property)
  obtain ⟨l,hl⟩ := h
  exact ⟨l,(referenceUV_orderedIncomingOwner_eq_iff z l i).2 hl⟩

/-- A bare-label owner map and the exterior degree of each block
reconstruct the ordered family uniquely. Its unordered weight can
therefore be bounded by summing over these allocations and dividing
by the factorial of the number of distinct blocks. -/
theorem referenceUV_orderedIncomingEncoding_injective {V : Type*} [Fintype V] {B b : ℕ} :
    Function.Injective (fun z : ReferenceUVOrderedIncomingFamilies V B b =>
      (referenceUV_orderedIncomingOwner z, fun i => (z.2 i).val.2)) := by
  intro x y h
  have hown : referenceUV_orderedIncomingOwner x = referenceUV_orderedIncomingOwner y :=
    congrArg Prod.fst h
  have hdeg := congrArg Prod.snd h
  have hb (i : Fin b) : (x.2 i).val = (y.2 i).val := by
    apply Prod.ext
    · apply Subtype.ext
      ext l
      simp only [← referenceUV_orderedIncomingOwner_eq_iff, hown]
    · exact congrFun hdeg i
  have hset : x.1 = y.1 := by
    apply Subtype.ext
    ext B0
    constructor
    · intro hB
      let i := x.2.symm ⟨B0,hB⟩
      have hi : (x.2 i).val = B0 := congrArg Subtype.val (x.2.apply_symm_apply ⟨B0,hB⟩)
      rw [← hi, hb]
      exact (y.2 i).property
    · intro hB
      let i := y.2.symm ⟨B0,hB⟩
      have hi : (y.2 i).val = B0 := congrArg Subtype.val (y.2.apply_symm_apply ⟨B0,hB⟩)
      rw [← hi, ← hb]
      exact (x.2 i).property
  rcases x with ⟨S,e⟩
  rcases y with ⟨T,f⟩
  dsimp only at hset hb
  subst T
  have he : e = f := Equiv.ext fun i => Subtype.ext (hb i)
  subst f
  rfl

private theorem card_fiber_eq_of_embedding {X Y J : Type*} [Finite X] [Finite Y]
    (owner : Y → J) (i : J) (f : X ↪ Y)
    (he : ∀ y, owner y = i ↔ y ∈ Set.range f) :
    Nat.card {y // owner y = i} = Nat.card X := by
  let g : X → {y // owner y = i} := fun x => ⟨f x, (he _).mpr ⟨x,rfl⟩⟩
  have hi : Function.Injective g := fun _ _ hh => f.injective (congrArg Subtype.val hh)
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := (he y.val).mp y.property
    exact ⟨x,Subtype.ext hx⟩
  exact Nat.card_congr (Equiv.ofBijective g ⟨hi,hs⟩).symm

/-- The two owner maps of an ordered occupied family have fibers of
the precise coupling and source degrees used in its factorial weights. -/
theorem referenceUV_orderedIncomingOwner_fiberCards {r q B b : ℕ}
    (z : ReferenceUVOrderedIncomingFamilies (Fin (r+q)) B b)
    (layout : ReferenceUVIncomingBlockEnumeration z.1.val) (i : Fin b) :
    (Nat.card {l : Fin r // referenceUV_orderedIncomingOwner z (finSumFinEquiv (.inl l)) = i} =
      layout.couplingOrder (z.2 i)) ∧
    (Nat.card {l : Fin q // referenceUV_orderedIncomingOwner z (finSumFinEquiv (.inr l)) = i} =
      layout.sourceOrder (z.2 i)) := by
  classical
  let e := layout.couplingLabels (z.2 i)
  let t := layout.sourceLabels (z.2 i)
  let σ := finSumFinEquiv (m := r) (n := q)
  let σ' := finSumFinEquiv (m := layout.couplingOrder (z.2 i)) (n := layout.sourceOrder (z.2 i))
  have hb (a : Fin r ⊕ Fin q) :
      referenceUV_orderedIncomingOwner z (σ a) = i ↔
        ∃ l : Fin (layout.couplingOrder (z.2 i)) ⊕ Fin (layout.sourceOrder (z.2 i)),
          (e.sumMap t) l = a := by
    rw [referenceUV_orderedIncomingOwner_eq_iff, ← layout.labels_eq (z.2 i)]
    constructor
    · intro ha
      obtain ⟨p,_,hp⟩ := Finset.mem_map.mp ha
      obtain ⟨l,rfl⟩ := σ'.surjective p
      change σ ((e.sumMap t) (σ'.symm (σ' l))) = σ a at hp
      rw [σ'.symm_apply_apply] at hp
      exact ⟨l,σ.injective hp⟩
    · rintro ⟨l,rfl⟩
      refine Finset.mem_map.mpr ⟨σ' l, Finset.mem_univ _, ?_⟩
      change σ ((e.sumMap t) (σ'.symm (σ' l))) = σ ((e.sumMap t) l)
      rw [σ'.symm_apply_apply]
  constructor
  · have h (l : Fin r) : referenceUV_orderedIncomingOwner z (σ (.inl l)) = i ↔ l ∈ Set.range e := by
      rw [hb]
      constructor
      · rintro ⟨a,ha⟩
        cases a with
        | inl k => exact ⟨k,Sum.inl.inj ha⟩
        | inr k => cases ha
      · rintro ⟨k,rfl⟩
        exact ⟨.inl k,rfl⟩
    simpa only [Nat.card_fin] using
      card_fiber_eq_of_embedding (fun l => referenceUV_orderedIncomingOwner z (σ (.inl l))) i e h
  · have h (l : Fin q) : referenceUV_orderedIncomingOwner z (σ (.inr l)) = i ↔ l ∈ Set.range t := by
      rw [hb]
      constructor
      · rintro ⟨a,ha⟩
        cases a with
        | inl k => cases ha
        | inr k => exact ⟨k,Sum.inr.inj ha⟩
      · rintro ⟨k,rfl⟩
        exact ⟨.inr k,rfl⟩
    simpa only [Nat.card_fin] using
      card_fiber_eq_of_embedding (fun l => referenceUV_orderedIncomingOwner z (σ (.inr l))) i t h

/-- The exact source-slot assignment identifies all output source
color words with independently colored source words at each block.
This also factors the unrestricted incoming fermion color sum. -/
theorem referenceUV_orderedSourceColors_sum_product
    {q b : ℕ} (Q F : Fin b → ℕ) (T : Fin q ≃ Σ i, Fin (Q i))
    (A : ∀ i, (Fin (Q i) → Bool) → (Fin (F i) → Bool × Bool) → ℝ≥0∞) :
    (∑ χ : Fin q → Bool, ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∏ i, A i (fun j => χ (T.symm ⟨i,j⟩)) (β i)) =
      ∏ i, ∑ χ : Fin (Q i) → Bool, ∑ β : Fin (F i) → Bool × Bool, A i χ β := by
  classical
  let e : (Fin q → Bool) ≃ (∀ i, Fin (Q i) → Bool) :=
    (Equiv.arrowCongr T (Equiv.refl Bool)).trans (Equiv.piCurry (fun _ _ => Bool))
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro χ
  rw [Fintype.prod_sum]
  rfl

end TiltedIsing.Impl.RG
