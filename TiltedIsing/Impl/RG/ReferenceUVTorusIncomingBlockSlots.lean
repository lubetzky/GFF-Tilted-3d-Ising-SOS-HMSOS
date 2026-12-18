-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockCumulants
public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockReadout
import Mathlib.Tactic

/-! # Source slots of a compatible incoming block family -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The full-label constraint on the formal block sum says that each
bare insertion belongs to exactly one incoming block. -/
theorem referenceUV_incomingBlocks_filter_card_eq_one
    {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (S : Finset (ReferenceUVIncomingBlock V m))
    (hS : referenceUV_labelIndex (Finset.univ : Finset V) =
      referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S)) (l : V) :
    (S.filter (fun i => l ∈ i.1.val)).card = 1 := by
  classical
  have h := congrArg (fun a : V →₀ ℕ => a l) hS
  simp only [referenceUV_blockIndex, Finsupp.sum_apply,
    referenceUV_labelIndex_apply, Finset.mem_univ, ite_true] at h
  unfold Finsupp.sum at h
  rw [referenceUV_labelIndex_support] at h
  apply Eq.trans _ h.symm
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i hi => by
    simp [hi, referenceUV_incomingBlockIndex]

/-- The separate source enumerations of the compatible incoming
blocks enumerate the original source labels exactly once. This is the
source side of the retained-slot map for the finite contraction. -/
theorem referenceUV_incomingBlocks_sourceEquiv_exists
    {r q m : ℕ} (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) m))
    (hS : referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))) =
      referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S))
    (r' q' : S → ℕ) (e : ∀ i, Fin (r' i) ↪ Fin r) (t : ∀ i, Fin (q' i) ↪ Fin q)
    (hE : ∀ i : S, (Finset.univ : Finset (Fin (r' i+q' i))).map
      (referenceUV_bareBlockEmbedding (e i) (t i)) = i.val.1.val) :
    ∃ T : Fin q ≃ Σ i, Fin (q' i), ∀ l, t (T l).1 (T l).2 = l := by
  classical
  let b := finSumFinEquiv (m := r) (n := q)
  let F : (Σ i, Fin (q' i)) → Fin q := fun a => t a.1 a.2
  have hmem (i : S) (l : Fin q) :
      b (Sum.inr l) ∈ i.val.1.val ↔ ∃ j : Fin (q' i), t i j = l := by
    let b' := finSumFinEquiv (m := r' i) (n := q' i)
    rw [← hE i]
    constructor
    · intro h
      obtain ⟨p, _, hp⟩ := Finset.mem_map.mp h
      obtain ⟨a, rfl⟩ := b'.surjective p
      change b ((e i).sumMap (t i) (b'.symm (b' a))) = b (Sum.inr l) at hp
      rw [Equiv.symm_apply_apply] at hp
      have he := b.injective hp
      rcases a with a | a
      · cases he
      · exact ⟨a, Sum.inr.inj he⟩
    · rintro ⟨j, rfl⟩
      refine Finset.mem_map.mpr ⟨b' (.inr j), Finset.mem_univ _, ?_⟩
      change b ((e i).sumMap (t i) (b'.symm (b' (.inr j)))) = b (.inr (t i j))
      rw [Equiv.symm_apply_apply]
      rfl
  have hsingle (l : Fin q) : ∃ i : S, ∀ a : S, b (.inr l) ∈ a.val.1.val ↔ a = i := by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (referenceUV_incomingBlocks_filter_card_eq_one S hS
      (b (.inr l)))
    have hiS : i ∈ S := Finset.filter_subset _ _ (by rw [hi]; exact Finset.mem_singleton_self _)
    refine ⟨⟨i,hiS⟩, fun a => ?_⟩
    rw [Subtype.ext_iff, ← Finset.mem_singleton, ← hi, Finset.mem_filter, and_iff_right a.property]
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨i, a⟩ ⟨j, c⟩ h
      change t i a = t j c at h
      obtain ⟨p, hp⟩ := hsingle (t i a)
      have hi := (hp i).mp ((hmem i _).mpr ⟨a,rfl⟩)
      have hj := (hp j).mp ((hmem j _).mpr ⟨c,h.symm⟩)
      have he : i = j := hi.trans hj.symm
      clear hi hj hp
      subst j
      exact congrArg (fun z : Fin (q' i) => (⟨i,z⟩ : Σ a, Fin (q' a))) ((t i).injective h)
    · intro l
      obtain ⟨i, hi⟩ := hsingle l
      obtain ⟨a, ha⟩ := (hmem i l).mp ((hi i).mpr rfl)
      exact ⟨⟨i,a⟩,ha⟩
  let E := Equiv.ofBijective F hF
  exact ⟨E.symm, E.apply_symm_apply⟩

/-- Enumerate all the occupied blocks of the actual formal shell
sum. The source equivalence is part of the chosen enumeration, so
every original source probe is assigned to exactly one block. -/
theorem referenceUV_incomingBlocks_enumerate_of_fullLabel
    {r q m : ℕ} (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) m))
    (hS : referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))) =
      referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S)) :
    ∃ (r' q' : S → ℕ) (e : ∀ i, Fin (r' i) ↪ Fin r) (t : ∀ i, Fin (q' i) ↪ Fin q)
      (T : Fin q ≃ Σ i, Fin (q' i)),
      (∀ i : S, (Finset.univ : Finset (Fin (r' i+q' i))).map
          (referenceUV_bareBlockEmbedding (e i) (t i)) = i.val.1.val) ∧
      (∀ i, 0 < r' i+q' i) ∧ (∀ l, t (T l).1 (T l).2 = l) := by
  classical
  have h (i : S) := referenceUV_bareBlockEmbedding_exists i.val.1.val
  choose r' q' e t hE hCard using h
  obtain ⟨T,hT⟩ := referenceUV_incomingBlocks_sourceEquiv_exists S hS r' q' e t hE
  refine ⟨r',q',e,t,T,hE,?_,hT⟩
  intro i
  rw [hCard i]
  exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
    (by simpa [referenceUV_occupiedLabelSets] using i.val.1.property))

/-- Coupling and source enumerations determined by an occupied family.
The data depend on bare labels and exterior degrees only. -/
structure ReferenceUVIncomingBlockEnumeration {r q m : ℕ}
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) m)) where
  couplingOrder : S → ℕ
  sourceOrder : S → ℕ
  couplingLabels : ∀ i, Fin (couplingOrder i) ↪ Fin r
  sourceLabels : ∀ i, Fin (sourceOrder i) ↪ Fin q
  sourceSlots : Fin q ≃ Σ i, Fin (sourceOrder i)
  labels_eq (i : S) :
    (Finset.univ : Finset (Fin (couplingOrder i + sourceOrder i))).map
      (referenceUV_bareBlockEmbedding (couplingLabels i) (sourceLabels i)) = i.val.1.val
  occupied (i : S) : 0 < couplingOrder i + sourceOrder i
  sourceSlots_label (l : Fin q) : sourceLabels (sourceSlots l).1 (sourceSlots l).2 = l

/-- Choose the bare label enumerations once for a compatible family. -/
noncomputable def referenceUV_incomingBlockEnumeration
    {r q m : ℕ} (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) m))
    (hS : referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))) =
      referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S)) :
    ReferenceUVIncomingBlockEnumeration S :=
  Classical.choice <| by
    obtain ⟨r', q', e, t, T, hE, hpos, hT⟩ :=
      referenceUV_incomingBlocks_enumerate_of_fullLabel S hS
    exact ⟨⟨r', q', e, t, T, hE, hpos, hT⟩⟩

end TiltedIsing.Impl.RG
