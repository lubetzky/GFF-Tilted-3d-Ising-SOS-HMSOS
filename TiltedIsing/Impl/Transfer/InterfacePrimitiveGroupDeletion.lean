-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePrimitiveGroupTail
public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsChange
import TiltedIsing.Impl.Interface.InterfaceGroupChangeDisjoint
import TiltedIsing.Impl.Interface.InterfacePerturbedGroupListEquiv

/-! # Deletion in the complete interface history law

Delete a whole regrouped component by reconstructing
the remaining compatible list. This retains the states of every other
group and the contact potential remains in both weights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal symmDiff TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

variable {n Θ₁ Θ₂ : ℕ+} {C₀ : ℕ}

private theorem toggle_erase_symmDiff {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (F : Finset α) (f : γ → Finset α) (L : Finset γ) {g : γ} (hg : g ∈ L)
    (hdis : ∀ j ∈ L.erase g, Disjoint (f j) (f g)) :
    (F ∆ L.biUnion f) ∆ (F ∆ (L.erase g).biUnion f) = f g := by
  have hpart : L.biUnion f = f g ∪ (L.erase g).biUnion f := by
    rw [← Finset.biUnion_insert, Finset.insert_erase hg]
  rw [hpart]
  ext p
  have hsep : ¬ (p ∈ (L.erase g).biUnion f ∧ p ∈ f g) := by
    rintro ⟨hp, hpg⟩
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    exact Finset.disjoint_left.mp (hdis j hj) hpj hpg
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  tauto

section

variable (U : InterfacePerturbation C₀) (β : ℝ) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

local notation "groups" => interfaceHistoryGroups (interfaceWitnessEnlargement U β M)
local notation "Group" => Finset (Finset (InterfaceAtomOf M))

/-- Delete the specified group, retaining the other group states exactly. -/
theorem interfacePrimitiveGroupDeletion_exists (G : Group) (X : InterfaceHistoryOf M) :
    ∃ Y : InterfaceHistoryOf M, groups Y = (groups X).erase G := by
  apply interfaceHistory_of_compatibleGroups _ (interfaceWitnessEnlargement_cover U β M)
  · intro g hg
    exact ⟨X, Finset.mem_of_mem_erase hg⟩
  · exact (interfaceHistoryGroups_pairwise_compatible _ X).mono
      (fun _ h => Finset.mem_of_mem_erase h)

/-- The deletion map on the fibre of histories containing the specified group. -/
noncomputable def interfacePrimitiveGroupDelete (G : Group)
    (X : {X : InterfaceHistoryOf M // G ∈ groups X}) : InterfaceHistoryOf M :=
  (interfacePrimitiveGroupDeletion_exists U β M G X.1).choose

/-- The complete group list of the deletion is exactly the original list
with the specified group erased. -/
theorem interfacePrimitiveGroupDelete_groups (G : Group)
    (X : {X : InterfaceHistoryOf M // G ∈ groups X}) :
    groups (interfacePrimitiveGroupDelete U β M G X) = (groups X.1).erase G :=
  (interfacePrimitiveGroupDeletion_exists U β M G X.1).choose_spec

/-- Reinserting the given group recovers the original history uniquely. -/
theorem interfacePrimitiveGroupDelete_injective (G : Group) :
    Function.Injective (interfacePrimitiveGroupDelete U β M G) := by
  intro X Y h
  apply Subtype.ext
  apply interfaceHistoryGroups_injective (interfaceWitnessEnlargement U β M)
  have he := congrArg groups h
  rw [interfacePrimitiveGroupDelete_groups, interfacePrimitiveGroupDelete_groups] at he
  simpa only [Finset.insert_erase X.2, Finset.insert_erase Y.2]
    using congrArg (insert G) he

/-- The only excess removed is the specified group's allocated excess. -/
theorem interfacePrimitiveGroupDelete_excess (G : Group)
    (X : {X : InterfaceHistoryOf M // G ∈ groups X}) :
    X.1.excess = (interfacePrimitiveGroupDelete U β M G X).excess +
      interfacePerturbedGroupEnergy G := by
  rw [interfaceHistory_excess_eq_groupEnergy_sum (interfaceWitnessEnlargement U β M) X.1,
    interfaceHistory_excess_eq_groupEnergy_sum (interfaceWitnessEnlargement U β M)
      (interfacePrimitiveGroupDelete U β M G X),
    interfacePrimitiveGroupDelete_groups]
  exact (Finset.sum_erase_add _ _ X.2).symm

/-- The contact-face difference under deletion is precisely the change set
of the deleted group, since no remaining group changes the same face. -/
theorem interfacePrimitiveGroupDelete_contactFaces (hn : 3 ≤ (n : ℕ)) (G : Group)
    (X : {X : InterfaceHistoryOf M // G ∈ groups X}) :
    interfacePhysicalContactFaces U hn M.1 M.2 X.1.periodicInterface ∆
      interfacePhysicalContactFaces U hn M.1 M.2
        (interfacePrimitiveGroupDelete U β M G X).periodicInterface =
      interfaceGroupContactChange' U hn M.1 M.2 G := by
  let enl := interfaceWitnessEnlargement U β M
  have htog := interfaceContactToggleIdentity' U hn M.1 M.2 enl
  have hX := htog X.1
  have hY := htog (interfacePrimitiveGroupDelete U β M G X)
  rw [interfacePrimitiveGroupDelete_groups] at hY
  rw [hX, hY]
  apply toggle_erase_symmDiff _ _ _ X.2
  intro g hg
  obtain ⟨hne, hg⟩ := Finset.mem_erase.mp hg
  exact interfaceGroupContactChange'_disjoint U hn M.1 M.2 enl X.1 g G hg X.2 hne

end

end TiltedIsing.Impl.Transfer
end
