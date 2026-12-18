-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedChoices
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity

/-! # Reindexing occupied-shell choices by the subsets at each vertex -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- A choice of fast slots on the complete ordered word is equivalent
to specifying the surviving slots of every occupied vertex. -/
noncomputable def packet7C3OccupiedSurvivingSubsets {n : ℕ} (f : Fin n → ℕ) :
    Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f))) ≃
      (∀ i, Finset (Fin (f i))) := by
  classical
  let σ := jetKernelOneStepInputEnum f
  refine ⟨fun S i => Finset.univ.filter (fun k => σ ⟨i,k⟩ ∉ S),
    fun R => Finset.univ.filter (fun k => (σ.symm k).2 ∉ R (σ.symm k).1), ?_, ?_⟩
  · intro S
    ext k
    simp
  · intro R
    funext i
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    rw [σ.symm_apply_apply]

theorem packet7C3OccupiedSurvivingSubsets_mem {n : ℕ} {f : Fin n → ℕ}
    (S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f))))
    (i : Fin n) (k : Fin (f i)) :
    k ∈ packet7C3OccupiedSurvivingSubsets f S i ↔ jetKernelOneStepInputEnum f ⟨i,k⟩ ∉ S := by
  classical
  simp [packet7C3OccupiedSurvivingSubsets]

/-- The capacity of a vertex in the signed occupied expansion counts
exactly its fast occurrences, so the branching budget applies to the
reindexed subsets with the original valence. -/
theorem packet7C3OccupiedSurvivingSubsets_capacity
    {n : ℕ} {f : Fin n → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f)))) :
    let σ := jetKernelOneStepInputEnum f
    let role := firstTreeChoiceRole (fun k => (β (σ.symm k).1 (σ.symm k).2).2) S
    ∀ (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack) (i : Fin n),
      let m := firstTreeRoleCount role .fastBlack
      let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role h)
      Nat.card {j : Fin m ⊕ Fin m // Sum.elim A.blackVertex A.whiteVertex j = i} =
        f i - (packet7C3OccupiedSurvivingSubsets f S i).card := by
  classical
  intro σ role h i
  let R := packet7C3OccupiedSurvivingSubsets f S
  let κ (i : Fin n) (k : Fin (f i)) : Option (Fin 1) := if k ∈ R i then some 0 else none
  have hSlots : referenceUV_placedSlots κ i = R i := by
    ext k
    by_cases hk : k ∈ R i <;> simp [referenceUV_placedSlots, κ, hk]
  have hRole : referenceUV_torusPlacedRole β κ = role := by
    funext k
    let a := σ.symm k
    have hk : a.2 ∈ R a.1 ↔ k ∉ S := by
      have ha : (⟨a.1, a.2⟩ : JetKernelOneStepInputSlots f) = a := by cases a; rfl
      change a.2 ∈ packet7C3OccupiedSurvivingSubsets f S a.1 ↔ k ∉ S
      rw [packet7C3OccupiedSurvivingSubsets_mem, ha]
      exact Iff.rfl.trans (by rw [show jetKernelOneStepInputEnum f a = k from σ.apply_symm_apply k])
    by_cases hs : k ∈ S
    · have he : a.2 ∉ R a.1 := fun hm => hk.mp hm hs
      simp [referenceUV_torusPlacedRole, role, firstTreeChoiceRole, κ, σ, a, hs, he]
    · have he := hk.mpr hs
      simp [referenceUV_torusPlacedRole, role, firstTreeChoiceRole, κ, σ, a, hs, he]
  have hCapacity (r : Fin (Fintype.card (JetKernelOneStepInputSlots f)) → FirstTreeFieldRole)
      (hr : referenceUV_torusPlacedRole β κ = r)
      (hb : firstTreeRoleCount r .fastWhite = firstTreeRoleCount r .fastBlack) :
      let m := firstTreeRoleCount r .fastBlack
      let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum r hb)
      Nat.card {j : Fin m ⊕ Fin m // Sum.elim A.blackVertex A.whiteVertex j = i} =
        f i - (R i).card := by
    subst r
    simpa only [hSlots] using referenceUV_torusPlaced_capacity β κ hb i
  exact hCapacity role hRole h

/-- The requested exterior degree is the sum of the surviving slot
counts of the occupied vertices. This identifies the degree filter of
the signed cumulant with the filter in the branching budget. -/
theorem packet7C3OccupiedSurvivingSubsets_sum_card
    {n : ℕ} {f : Fin n → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f)))) :
    let σ := jetKernelOneStepInputEnum f
    let role := firstTreeChoiceRole (fun k => (β (σ.symm k).1 (σ.symm k).2).2) S
    (firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack) →
      firstTreeRoleCount role .external =
        ∑ i, (packet7C3OccupiedSurvivingSubsets f S i).card := by
  classical
  intro σ role h
  let m := firstTreeRoleCount role .fastBlack
  let R := packet7C3OccupiedSurvivingSubsets f S
  let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role h)
  have hSlots : Fintype.card (JetKernelOneStepInputSlots f) = ∑ i, f i := by
    simp only [JetKernelOneStepInputSlots, Fintype.card_sigma, Fintype.card_fin]
  have hWord : m + m + firstTreeRoleCount role .external = ∑ i, f i := by
    rw [← hSlots]
    simpa only [Fintype.card_fin] using Fintype.card_congr (firstTreeBalancedRoleEnum role h)
  have hFast : ∑ i, (f i - (R i).card) = m + m := by
    let owner : Fin m ⊕ Fin m → Fin n := Sum.elim A.blackVertex A.whiteVertex
    have hCap (i : Fin n) : Nat.card {j // owner j = i} = f i - (R i).card :=
      packet7C3OccupiedSurvivingSubsets_capacity β S h i
    simp_rw [← hCap]
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv owner)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  have hPartition : ∑ i, f i = (∑ i, (f i - (R i).card)) + ∑ i, (R i).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      (Nat.sub_add_cancel ((R i).card_le_univ.trans_eq (Fintype.card_fin _))).symm
  exact Nat.add_left_cancel (hWord.trans (hPartition.trans (by rw [hFast])))

end TiltedIsing.Impl.Reference
