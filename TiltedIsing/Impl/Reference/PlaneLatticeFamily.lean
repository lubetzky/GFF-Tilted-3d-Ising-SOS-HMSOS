-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLatticeDatum
public import TiltedIsing.Impl.Reference.PlaneWordPermute
import Mathlib.Tactic

/-! # The lattice family of a plane datum is a block relabelling of the exchanged plane family

Step (b4-datum). The lattice occurrence family of the datum `planeLatticeDatum K π'`
with the words reordered by `π'⁻¹` has the same block pattern as the black/white exchanged
occurrence family of `K`. By `exists_relabelledFamily_of_pattern` the two differ by a block
relabelling. Since the two families live on slot carriers whose sizes agree only propositionally
(`d.pairs = K.pairs`, `d.external = K.degree`), the conclusion is a `HEq`. -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

section Generic

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Two occurrence families with the same words and owners are equal. -/
theorem GaussianOccurrenceFamily.ext_words_owner {N : ℕ} (a b : GaussianOccurrenceFamily V N)
    (hw : a.words = b.words) (ho : a.owner = b.owner) : a = b := by
  cases a with
  | mk w₁ o₁ s₁ p₁ =>
    cases b with
    | mk w₂ o₂ s₂ p₂ =>
      change w₁ = w₂ at hw
      change o₁ = o₂ at ho
      subst hw; subst ho
      rfl

variable {q t : ℕ}

theorem slotExchange_slotPerm (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t))
    (s : Fin (q + q + t)) :
    slotExchange q t (slotPerm κb κw κt s) = slotPerm κw κb κt (slotExchange q t s) := by
  obtain ⟨x, rfl⟩ := (slotEnum q t).surjective s
  rw [slotPerm_slotEnum, slotExchange_slotEnum, slotExchange_slotEnum, slotPerm_slotEnum]
  rcases x with i | i | i <;> simp

/-- Relabelling the exchanged family is exchanging the family relabelled with the roles of the
black and the white permutation swapped. -/
theorem relabelledFamily_exchangedFamily (A : GaussianOccurrenceFamily V (q + q + t))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    relabelledFamily (exchangedFamily A) κb κw κt =
      exchangedFamily (relabelledFamily A κw κb κt) := by
  apply GaussianOccurrenceFamily.ext_words_owner
  · funext v
    change ((A.words v).map (slotExchange q t).symm).map (slotPerm κb κw κt).symm =
      ((A.words v).map (slotPerm κw κb κt).symm).map (slotExchange q t).symm
    simp only [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply]
    set s' := (slotPerm κb κw κt).symm ((slotExchange q t).symm s) with hs'
    have h1 : slotPerm κb κw κt s' = (slotExchange q t).symm s := by
      rw [hs', Equiv.apply_symm_apply]
    have h2 : slotPerm κw κb κt (slotExchange q t s') = s := by
      rw [← slotExchange_slotPerm, h1, Equiv.apply_symm_apply]
    have h3 : slotExchange q t s' = (slotPerm κw κb κt).symm s :=
      (Equiv.apply_eq_iff_eq_symm_apply _).mp h2
    rw [Equiv.eq_symm_apply]
    exact h3
  · funext s
    change A.owner (slotExchange q t (slotPerm κb κw κt s)) =
      A.owner (slotPerm κw κb κt (slotExchange q t s))
    rw [slotExchange_slotPerm]

end Generic

section Pattern

variable {r : ℕ}

/-- Heterogeneous form of `exists_relabelledFamily_of_pattern`: the two slot carriers have sizes
that agree only propositionally. -/
theorem exists_relabelledFamily_of_pattern_of_eq {q₁ t₁ q₂ t₂ : ℕ} (hq : q₂ = q₁) (ht : t₂ = t₁)
    (a₁ : GaussianOccurrenceFamily (Fin (r + 1)) (q₁ + q₁ + t₁))
    (a₂ : GaussianOccurrenceFamily (Fin (r + 1)) (q₂ + q₂ + t₂))
    (hlen : ∀ v, (a₂.words v).length = (a₁.words v).length)
    (hpat : ∀ v (k : Fin (a₂.words v).length),
      blockKind ((slotEnum q₂ t₂).symm ((a₂.words v).get k)) =
        blockKind ((slotEnum q₁ t₁).symm ((a₁.words v).get (Fin.cast (hlen v) k)))) :
    ∃ κb κw : Equiv.Perm (Fin q₁), ∃ κt : Equiv.Perm (Fin t₁),
      HEq a₂ (relabelledFamily a₁ κb κw κt) := by
  subst hq; subst ht
  obtain ⟨κb, κw, κt, h⟩ := exists_relabelledFamily_of_pattern a₁ a₂ hlen hpat
  exact ⟨κb, κw, κt, heq_of_eq h⟩

variable {d : Fin (r + 1) → ℕ} {β : ∀ v, Fin (d v + 2) → Bool × Bool}

theorem planeLatticeDatum_length (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) (v : Fin (r + 1)) :
    ((planeLatticeDatum K π' hfe).family.words v).length = d v + 2 :=
  (planeLatticeDatum K π' hfe).length v

/-- The reordering of the words of the lattice family of a plane datum: the inverse of `π'`. -/
@[expose] noncomputable def planeWordPerm (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) (v : Fin (r + 1)) :
    Equiv.Perm (Fin ((planeLatticeDatum K π' hfe).family.words v).length) :=
  (finCongr (planeLatticeDatum_length K π' hfe v).symm).permCongr (π' v).symm

theorem permCongr_finCongr_val {n m : ℕ} (h : n = m) (p : Equiv.Perm (Fin n)) (i : Fin m) :
    (((finCongr h).permCongr p) i).val = (p ⟨i.val, h ▸ i.2⟩).val := by
  simp [Equiv.permCongr_apply]
  rfl

theorem wordPosPerm_planeWordPerm (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) (v : Fin (r + 1)) :
    wordPosPerm (planeWordPerm K π' hfe) d (planeLatticeDatum_length K π' hfe) v =
      (π' v).symm := by
  ext i
  simp only [wordPosPerm, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  rw [planeWordPerm, permCongr_finCongr_val]
  rfl

theorem planeLatticeDatum_family_get (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) (v : Fin (r + 1))
    (m : Fin ((planeLatticeDatum K π' hfe).family.words v).length) :
    ((planeLatticeDatum K π' hfe).family.words v).get m =
      (firstTreeBalancedRoleEnum
        (jetKernelOneStepInputRole (planeLatticeSelection K π')
          (fun i j => jetKernelOneStepColorRepresentative (planeLatticeColor β π' i j)))
        (planeLatticeDatum K π' hfe).balanced).symm
        (jetKernelOneStepInputEnum (fun v => d v + 2)
          ⟨v, Fin.cast (planeLatticeDatum_length K π' hfe v) m⟩) := by
  have hw := planeLatticeDatum_family_words K π' hfe v
  rw [List.get_of_eq hw m]
  exact List.getElem_ofFn _

/-- The exchange of the blocks `0` and `1`. -/
@[expose] def kindSwap (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 0 else i

theorem roleKind_roleSwap (ρ : FirstTreeFieldRole) : roleKind (roleSwap ρ) = kindSwap (roleKind ρ) := by
  cases ρ <;> decide

theorem blockKind_blockExchange_symm (q t : ℕ) (x : Fin q ⊕ (Fin q ⊕ Fin t)) :
    blockKind ((blockExchange q t).symm x) = kindSwap (blockKind x) := by
  rcases x with i | i | i
  · have : (blockExchange q t).symm (.inl i) = .inr (.inl i) := by
      rw [Equiv.symm_apply_eq]; simp
    rw [this]; simp [blockKind, kindSwap]
  · have : (blockExchange q t).symm (.inr (.inl i)) = .inl i := by
      rw [Equiv.symm_apply_eq]; simp
    rw [this]; simp [blockKind, kindSwap]
  · have : (blockExchange q t).symm (.inr (.inr i)) = .inr (.inr i) := by
      rw [Equiv.symm_apply_eq]; simp
    rw [this]; simp [blockKind, kindSwap]

theorem NativePositionRetainedSubset.blockKind_pick_symm
    (K : NativePositionRetainedSubset (fun v => d v + 2) β) (v : Fin (r + 1))
    (x : Fin (d v + 2)) :
    blockKind (K.pick.symm ⟨v, x⟩) =
      roleKind (K.role (jetKernelOneStepInputEnum (fun v => d v + 2) ⟨v, x⟩)) := by
  rw [← blockKind_balancedRoleEnum_symm K.role K.balanced
    (jetKernelOneStepInputEnum (fun v => d v + 2) ⟨v, x⟩)]
  congr 1

theorem planeLattice_slot_kind (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) (v : Fin (r + 1))
    (m : Fin ((planeLatticeDatum K π' hfe).family.words v).length) :
    blockKind ((slotEnum (planeLatticeDatum K π' hfe).pairs (planeLatticeDatum K π' hfe).external).symm
      (((planeLatticeDatum K π' hfe).family.words v).get m)) =
      roleKind (jetKernelOneStepInputRole (planeLatticeSelection K π')
        (fun i j => jetKernelOneStepColorRepresentative (planeLatticeColor β π' i j))
        (jetKernelOneStepInputEnum (fun v => d v + 2)
          ⟨v, Fin.cast (planeLatticeDatum_length K π' hfe v) m⟩)) := by
  rw [planeLatticeDatum_family_get]
  exact blockKind_balancedRoleEnum_symm _ _ _

theorem planeLattice_permuted_slot_kind (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) (v : Fin (r + 1))
    (k : Fin ((permuteWords (planeLatticeDatum K π' hfe).family
      (planeWordPerm K π' hfe)).words v).length)
    (hk : ((permuteWords (planeLatticeDatum K π' hfe).family
      (planeWordPerm K π' hfe)).words v).length = d v + 2) :
    blockKind ((slotEnum (planeLatticeDatum K π' hfe).pairs (planeLatticeDatum K π' hfe).external).symm
      (((permuteWords (planeLatticeDatum K π' hfe).family
        (planeWordPerm K π' hfe)).words v).get k)) =
      kindSwap (roleKind (K.role (jetKernelOneStepInputEnum (fun v => d v + 2)
        ⟨v, Fin.cast hk k⟩))) := by
  rw [permuteWords_get, planeLattice_slot_kind, planeLattice_role, planeSlotEquiv_enum,
    roleKind_roleSwap]
  have hw := wordPosPerm_planeWordPerm K π' hfe v
  have key : (π' v) (Fin.cast (planeLatticeDatum_length K π' hfe v)
      (planeWordPerm K π' hfe v (Fin.cast (permuteWords_length _ _ v) k))) = Fin.cast hk k := by
    rw [← Equiv.eq_symm_apply, ← hw]
    rfl
  rw [key]

theorem NativePositionRetainedSubset.exchanged_slot_kind
    (K : NativePositionRetainedSubset (fun v => d v + 2) β) (v : Fin (r + 1))
    (k : Fin ((exchangedFamily K.occurrences).words v).length)
    (hk : ((exchangedFamily K.occurrences).words v).length = d v + 2) :
    blockKind ((slotEnum K.pairs K.degree).symm (((exchangedFamily K.occurrences).words v).get k)) =
      kindSwap (roleKind (K.role (jetKernelOneStepInputEnum (fun v => d v + 2)
        ⟨v, Fin.cast hk k⟩))) := by
  have hw := exchanged_words K.occurrences K.pick (fun v => K.occurrences_words v) v
  have h1 : ((exchangedFamily K.occurrences).words v).get k =
      slotEnum K.pairs K.degree ((exchangedPick K.pick).symm ⟨v, Fin.cast hk k⟩) := by
    rw [List.get_of_eq hw k]
    exact List.getElem_ofFn _
  rw [h1, Equiv.symm_apply_apply]
  change blockKind ((blockExchange K.pairs K.degree).symm (K.pick.symm ⟨v, Fin.cast hk k⟩)) = _
  rw [blockKind_blockExchange_symm, K.blockKind_pick_symm]

/-- The lattice family of the datum of a plane datum, read in the order of the plane datum, is a
block relabelling of the black/white exchanged occurrence family of the retained subset. -/
theorem planeLatticeDatum_permuteWords_heq
    (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) :
    ∃ κb κw : Equiv.Perm (Fin K.pairs), ∃ κt : Equiv.Perm (Fin K.degree),
      HEq (permuteWords (planeLatticeDatum K π' hfe).family (planeWordPerm K π' hfe))
        (exchangedFamily (relabelledFamily K.occurrences κb κw κt)) := by
  have hlen₂ : ∀ v, ((permuteWords (planeLatticeDatum K π' hfe).family
      (planeWordPerm K π' hfe)).words v).length = d v + 2 := fun v => by
    rw [permuteWords_length, planeLatticeDatum_length]
  have hlen₁ : ∀ v, ((exchangedFamily K.occurrences).words v).length = d v + 2 := fun v => by
    change ((K.occurrences.words v).map _).length = _
    rw [List.length_map, K.occurrences_words, List.length_ofFn]
  obtain ⟨κb, κw, κt, h⟩ := exists_relabelledFamily_of_pattern_of_eq
    (planeLatticeDatum_pairs K π' hfe) (planeLatticeDatum_external K π' hfe)
    (exchangedFamily K.occurrences)
    (permuteWords (planeLatticeDatum K π' hfe).family (planeWordPerm K π' hfe))
    (fun v => (hlen₂ v).trans (hlen₁ v).symm)
    (fun v k => by
      refine (planeLattice_permuted_slot_kind K π' hfe v k (hlen₂ v)).trans ?_
      exact (NativePositionRetainedSubset.exchanged_slot_kind K v
        (Fin.cast ((hlen₂ v).trans (hlen₁ v).symm) k) (hlen₁ v)).symm)
  refine ⟨κw, κb, κt, ?_⟩
  rw [relabelledFamily_exchangedFamily] at h
  exact h

end Pattern

end TiltedIsing.Impl.Reference.Packet7R1
