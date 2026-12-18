-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedFibre
public import TiltedIsing.Impl.Reference.PositionTorusConnectedMaskedRead
import TiltedIsing.Impl.Reference.PlaneLatticeDatum
import TiltedIsing.Impl.Reference.PlaneSubsetWords

/-! # The positive retained subset determined by an occurrence enumeration -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1

private theorem placedRole_eq_of_slots
    {r : ℕ} {f : Fin (r+1) → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (S : ∀ i, Finset (Fin (f i))) (x : Σ i, Fin (f i)) :
    let k := Classical.choice (centeredProjected_placement_exists S)
    referenceUV_torusPlacedRole β k.val (jetKernelOneStepInputEnum f x) =
      if x.2 ∈ S x.1 then .external else if (β x.1 x.2).2 then .fastBlack else .fastWhite := by
  intro k
  have he := congrArg (fun s : ∀ i, Finset (Fin (f i)) => x.2 ∈ s x.1) k.property.2
  have hequiv : (jetKernelOneStepInputEnum f).symm (jetKernelOneStepInputEnum f x) = x :=
    (jetKernelOneStepInputEnum f).symm_apply_apply x
  unfold referenceUV_torusPlacedRole
  dsimp only
  rw [hequiv]
  generalize ho : k.val x.1 x.2 = o
  cases o with
  | none =>
      have hn : x.2 ∉ S x.1 := by
        have h : x.2 ∈ referenceUV_placedSlots k.val x.1 ↔ x.2 ∈ S x.1 := Iff.of_eq he
        simpa [referenceUV_placedSlots, ho] using h.symm
      simp [hn]
  | some l =>
      have hy : x.2 ∈ S x.1 := by
        have h : x.2 ∈ referenceUV_placedSlots k.val x.1 ↔ x.2 ∈ S x.1 := Iff.of_eq he
        exact h.mp (by simp [referenceUV_placedSlots, ho])
      simp [hy]

private theorem roleCounts_of_pick
    {q n N : ℕ} (R : Fin N → FirstTreeFieldRole)
    (E : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Fin N)
    (hb : ∀ i, R (E (.inl i)) = .fastBlack)
    (hw : ∀ i, R (E (.inr (.inl i))) = .fastWhite)
    (hn : ∀ i, R (E (.inr (.inr i))) = .external) :
    firstTreeRoleCount R .fastBlack = q ∧ firstTreeRoleCount R .fastWhite = q ∧
      firstTreeRoleCount R .external = n := by
  classical
  have hB : Function.Bijective (fun i : Fin q => (⟨E (.inl i), hb i⟩ : {x // R x = .fastBlack})) := by
    refine ⟨fun i j h => Sum.inl_injective (E.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := E.surjective x
    rcases y with y | y | y
    · exact ⟨y,rfl⟩
    · simp only [hw] at hx
      cases hx
    · simp only [hn] at hx
      cases hx
  have hW : Function.Bijective (fun i : Fin q =>
      (⟨E (.inr (.inl i)), hw i⟩ : {x // R x = .fastWhite})) := by
    refine ⟨fun i j h => Sum.inl_injective (Sum.inr_injective (E.injective (congrArg Subtype.val h))), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := E.surjective x
    rcases y with y | y | y
    · simp only [hb] at hx
      cases hx
    · exact ⟨y,rfl⟩
    · simp only [hn] at hx
      cases hx
  have hN : Function.Bijective (fun i : Fin n =>
      (⟨E (.inr (.inr i)), hn i⟩ : {x // R x = .external})) := by
    refine ⟨fun i j h => Sum.inr_injective (Sum.inr_injective (E.injective (congrArg Subtype.val h))), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := E.surjective x
    rcases y with y | y | y
    · simp only [hb] at hx
      cases hx
    · simp only [hw] at hx
      cases hx
    · exact ⟨y,rfl⟩
  exact ⟨(Fintype.card_congr (Equiv.ofBijective _ hB)).symm.trans (Fintype.card_fin q),
    (Fintype.card_congr (Equiv.ofBijective _ hW)).symm.trans (Fintype.card_fin q),
    (Fintype.card_congr (Equiv.ofBijective _ hN)).symm.trans (Fintype.card_fin n)⟩

/-- The surviving slots of a positive occurrence enumeration form a
balanced native subset. Its degree and number of pairs are those of the
original enumeration. -/
theorem finiteWindowRetainedSubset_of_occurrencePick
    {r q n : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (hn : 0 < n)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (β (pick (.inl i)).1 (pick (.inl i)).2).2 = true)
    (hw : ∀ i, (β (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).2 = false) :
    ∃ K : NativePositionRetainedSubset f β, K.pairs = q ∧ K.degree = n ∧
      ∀ i l, l ∈ K.slots i ↔ blockKind (pick.symm ⟨i,l⟩) = 2 := by
  classical
  let S (i : Fin (r+1)) : Finset (Fin (f i)) :=
    Finset.univ.filter (fun l => blockKind (pick.symm ⟨i,l⟩) = 2)
  let k := Classical.choice (centeredProjected_placement_exists S)
  let R := referenceUV_torusPlacedRole β k.val
  let E := pick.trans (jetKernelOneStepInputEnum f)
  have hRole (x : Fin q ⊕ (Fin q ⊕ Fin n)) :
      R (E x) =
        if blockKind x = 2 then .external else
          if (β (pick x).1 (pick x).2).2 then .fastBlack else .fastWhite := by
    change R (jetKernelOneStepInputEnum f (pick x)) = _
    refine (placedRole_eq_of_slots β S (pick x)).trans ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have heta : (⟨(pick x).1,(pick x).2⟩ : Σ i, Fin (f i)) = pick x := by
      cases pick x
      rfl
    rw [heta, Equiv.symm_apply_apply]
  obtain ⟨hB, hW, hN⟩ := roleCounts_of_pick R E
    (fun i => by rw [hRole, hb]; simp [blockKind])
    (fun i => by rw [hRole, hw]; simp [blockKind])
    (fun i => by rw [hRole]; simp [blockKind])
  have hDegree : firstTreeRoleCount R .external = ∑ i, (S i).card := by
    simpa only [Fintype.card_fin] using
      Fintype.card_congr (nativeCenteredExternalLabels β k.val k.property.1)
  have hBalance : NativePositionSlotsBalanced β S := hW.trans hB.symm
  let K := nativePositionRetainedSubsetOfSlots hf β ⟨S, (hDegree.symm.trans hN).symm ▸ hn, hBalance⟩
  refine ⟨K, hB, hN, fun _ _ => ?_⟩
  simp only [K, nativePositionRetainedSubsetOfSlots, S, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem finiteWindowRetainedSubset_pick_role
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (x : Σ i, Fin (f i)) :
    blockKind (K.pick.symm x) = roleKind (K.role (jetKernelOneStepInputEnum f x)) := by
  let E := jetKernelOneStepInputEnum f
  let s := slotEnum K.pairs K.degree
  have hpick : K.pick = s.trans
      ((firstTreeBalancedRoleEnum K.role K.balanced).trans E.symm) :=
    centeredProjectedWickSlot_eq β K.placement K.balanced
  change blockKind (K.pick.symm x) = roleKind (K.role (E x))
  rw [← blockKind_balancedRoleEnum_symm K.role K.balanced (E x), hpick] <;> rfl

/-- The external role of a native occurrence is exactly membership in
the retained subset, independently of the chosen occurrence order. -/
theorem finiteWindowRetainedSubset_mem_iff_external
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (i : Fin (r+1)) (l : Fin (f i)) :
    l ∈ K.slots i ↔ blockKind (K.pick.symm ⟨i,l⟩) = 2 := by
  have hR : K.role (jetKernelOneStepInputEnum f ⟨i,l⟩) =
      if l ∈ K.slots i then .external
      else if (β i l).2 then .fastBlack else .fastWhite :=
    placedRole_eq_of_slots β K.slots ⟨i,l⟩
  rw [finiteWindowRetainedSubset_pick_role, hR]
  by_cases h : l ∈ K.slots i
  · simp [h, roleKind]
  · by_cases hβ : (β i l).2 = true <;> simp [h, hβ, roleKind]

/-- Cut colours and equality of the retained slot set give the same
three-block role assignment as the native retained enumeration. -/
theorem finiteWindowRetainedSubset_pick_roles
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β)
    (Q : Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (β (Q (.inl i)).1 (Q (.inl i)).2).2 = true)
    (hw : ∀ i, (β (Q (.inr (.inl i))).1 (Q (.inr (.inl i))).2).2 = false)
    (hSlots : ∀ i l, l ∈ K.slots i ↔ blockKind (Q.symm ⟨i,l⟩) = 2) :
    ∀ l, blockKind (K.pick.symm (Q l)) = blockKind l := by
  let E := jetKernelOneStepInputEnum f
  intro l
  rw [finiteWindowRetainedSubset_pick_role]
  have hR : K.role (E (Q l)) =
      if (Q l).2 ∈ K.slots (Q l).1 then .external
      else if (β (Q l).1 (Q l).2).2 then .fastBlack else .fastWhite :=
    placedRole_eq_of_slots β K.slots (Q l)
  rw [hR]
  have heta : (⟨(Q l).fst,(Q l).snd⟩ : Σ i, Fin (f i)) = Q l := by
    cases Q l
    rfl
  simp only [hSlots, heta, Equiv.symm_apply_apply]
  rcases l with i | i | i
  · simp [blockKind, roleKind, hb]
  · simp [blockKind, roleKind, hw]
  · simp [blockKind, roleKind]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
