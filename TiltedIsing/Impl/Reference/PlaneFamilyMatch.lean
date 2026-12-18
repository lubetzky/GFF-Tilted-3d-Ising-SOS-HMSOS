-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRelabel
import Mathlib.Tactic

/-! # Two occurrence families with the same block pattern differ by a block relabelling

Step (b4-datum). Two occurrence families `a₁`, `a₂` on the same slot carrier, with words
of equal length, are said to have the same block pattern if the `k`-th slot of every word lies in
the same block (black, white or retained) in both. Then the permutation of the slots that sends
the `k`-th slot of each word of `a₂` to the `k`-th slot of the same word of `a₁` preserves the
three blocks, hence is `blockPerm κb κw κt`, and `a₂` is `relabelledFamily a₁ κb κw κt`. -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

section

variable {r q t : ℕ}

/-- The block of a three-block slot index. -/
@[expose] def blockKind : Fin q ⊕ (Fin q ⊕ Fin t) → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

/-- A permutation of the three blocks of slots that maps each block to itself is a
`blockPerm`. -/
theorem exists_blockPerm (ψ : Equiv.Perm (Fin q ⊕ (Fin q ⊕ Fin t)))
    (h : ∀ x, blockKind (ψ x) = blockKind x) :
    ∃ κb κw : Equiv.Perm (Fin q), ∃ κt : Equiv.Perm (Fin t), ψ = blockPerm κb κw κt := by
  have h1 : Set.MapsTo ψ (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    have hi := h (.inl i)
    rcases hψ : ψ (.inl i) with j | j
    · exact ⟨j, rfl⟩
    · rw [hψ] at hi
      rcases j with j | j <;> simp [blockKind] at hi
  obtain ⟨⟨κb, κ'⟩, hκ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h1
  have hψ : ψ = Equiv.sumCongr κb κ' := by rw [← hκ]; rfl
  have h2 : Set.MapsTo κ' (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    have hi := h (.inr (.inl i))
    rw [hψ] at hi
    rcases hk : κ' (.inl i) with j | j
    · exact ⟨j, rfl⟩
    · simp [hk, blockKind] at hi
  obtain ⟨⟨κw, κt⟩, hκ2⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h2
  refine ⟨κb, κw, κt, ?_⟩
  have hκ' : κ' = Equiv.sumCongr κw κt := by rw [← hκ2]; rfl
  rw [hψ, hκ']
  rfl

/-- Two occurrence families with the same block pattern differ by a block relabelling. -/
theorem exists_relabelledFamily_of_pattern
    (a₁ a₂ : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (hlen : ∀ v, (a₂.words v).length = (a₁.words v).length)
    (hpat : ∀ v (k : Fin (a₂.words v).length),
      blockKind ((slotEnum q t).symm ((a₂.words v).get k)) =
        blockKind ((slotEnum q t).symm ((a₁.words v).get (Fin.cast (hlen v) k)))) :
    ∃ κb κw : Equiv.Perm (Fin q), ∃ κt : Equiv.Perm (Fin t),
      a₂ = relabelledFamily a₁ κb κw κt := by
  let φ : Fin (q + q + t) ≃ Fin (q + q + t) :=
    a₂.wordSlotsEquiv.symm.trans
      ((Equiv.sigmaCongrRight fun v => finCongr (hlen v)).trans a₁.wordSlotsEquiv)
  have hφ : ∀ v (k : Fin (a₂.words v).length),
      φ ((a₂.words v).get k) = (a₁.words v).get (Fin.cast (hlen v) k) := by
    intro v k
    change a₁.wordSlotsEquiv ((Equiv.sigmaCongrRight fun v => finCongr (hlen v))
      (a₂.wordSlotsEquiv.symm ((a₂.words v).get k))) = _
    have : a₂.wordSlotsEquiv.symm ((a₂.words v).get k) = ⟨v, k⟩ :=
      a₂.wordSlotsEquiv.symm_apply_eq.mpr rfl
    rw [this]
    rfl
  let ψ : Equiv.Perm (Fin q ⊕ (Fin q ⊕ Fin t)) :=
    (slotEnum q t).trans (φ.trans (slotEnum q t).symm)
  have hψ : ∀ x, blockKind (ψ x) = blockKind x := by
    intro x
    obtain ⟨⟨v, k⟩, hk⟩ := a₂.wordSlotsEquiv.surjective (slotEnum q t x)
    have hk' : (a₂.words v).get k = slotEnum q t x := hk
    change blockKind ((slotEnum q t).symm (φ (slotEnum q t x))) = _
    rw [← hk', hφ, ← hpat v k, hk']
    simp
  obtain ⟨κb, κw, κt, hκ⟩ := exists_blockPerm ψ hψ
  refine ⟨κb, κw, κt, ?_⟩
  have hperm : slotPerm κb κw κt = φ := by
    refine Equiv.ext fun s => ?_
    obtain ⟨x, rfl⟩ := (slotEnum q t).surjective s
    rw [slotPerm_slotEnum, ← hκ]
    simp [ψ]
  have hwords : ∀ v, a₂.words v = (relabelledFamily a₁ κb κw κt).words v := by
    intro v
    change a₂.words v = (a₁.words v).map (slotPerm κb κw κt).symm
    rw [hperm]
    apply List.ext_get
    · simp [hlen v]
    · intro n h1 h2
      simp only [List.get_eq_getElem, List.getElem_map]
      have := hφ v ⟨n, h1⟩
      simp only [List.get_eq_getElem, Fin.cast_mk] at this
      rw [← this]
      simp
  have howner : a₂.owner = (relabelledFamily a₁ κb κw κt).owner := by
    funext s
    obtain ⟨⟨v, k⟩, hk⟩ := a₂.wordSlotsEquiv.surjective s
    have hk' : (a₂.words v).get k = s := hk
    subst hk'
    change a₂.owner ((a₂.words v).get k) = a₁.owner (slotPerm κb κw κt ((a₂.words v).get k))
    rw [hperm, hφ, a₂.support v _ (List.get_mem _ _), a₁.support v _ (List.get_mem _ _)]
  cases a₂ with
  | mk w₂ o₂ s₂ p₂ =>
    cases hrel : relabelledFamily a₁ κb κw κt with
    | mk w₃ o₃ s₃ p₃ =>
      have e1 : w₂ = w₃ := by
        funext v
        have := hwords v
        rw [hrel] at this
        exact this
      have e2 : o₂ = o₃ := by
        have := howner
        rw [hrel] at this
        exact this
      subst e1; subst e2
      rfl

end

end TiltedIsing.Impl.Reference.Packet7R1
