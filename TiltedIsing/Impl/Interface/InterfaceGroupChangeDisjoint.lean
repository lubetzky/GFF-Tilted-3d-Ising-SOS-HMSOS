-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupCubeLocality
public import TiltedIsing.Impl.Interface.InterfacePerturbedGroupListEquiv

/-! # Disjointness of the contact changes of distinct groups

§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: the groups of a history are independently
insertable and the switching exchanges whole groups, so the contact plaquettes changed by two
distinct groups of one history are disjoint.  A plaquette changed by a group has an endpoint cube
changed by that group; a cube changed by two groups is excluded by column ownership, and two
bond-adjacent cubes changed by two groups are excluded by the cube-level locality
`interfaceGroupCubeLocality`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical symmDiff
noncomputable section

section Change

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- A cube is never changed by two distinct groups of one history: the owner atoms of the column
are distinct (their expanded patterns are disjoint and nonempty) and distinct atoms of the
decomposition never own the same column. -/
theorem interfaceGroupSurface_changedCube_unique
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (g g' : Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))
    (hg : g ∈ interfaceHistoryGroups enlarge X) (hg' : g' ∈ interfaceHistoryGroups enlarge X)
    (hne : g ≠ g') (c : Cube) (h1 : (interfaceGroupSurface g).1 c ≠ φ.1 c)
    (h2 : (interfaceGroupSurface g').1 c ≠ φ.1 c) : False := by
  rcases interfaceGroupSurface_owner enlarge X g hg c with ⟨G, hG, hown, -, -⟩ | ⟨hs, -⟩
  · rcases interfaceGroupSurface_owner enlarge X g' hg' c with ⟨G', hG', hown', -, -⟩ | ⟨hs', -⟩
    · have hGG : G ≠ G' := by
        rintro rfl
        have hd := interfaceHistoryGroups_pattern_disjoint enlarge X g g' hg hg' hne G hG G hG'
        have hemp := (Finset.disjoint_self_iff_empty _).mp hd
        have hne' := interfacePerturbedExpandedPattern_nonempty G
        rw [hemp] at hne'
        exact Finset.not_nonempty_empty hne'
      have hdisj := interfaceBudgetCollection_projectedDisjoint_lifted
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
        (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) X
          (interfacePositiveBudget_historyFootprintsInReference X))
      exact interfaceAtomOwns_unique
        (hdisj G (interfaceHistoryGroups_atoms_subset enlarge X g hg hG) G'
          (interfaceHistoryGroups_atoms_subset enlarge X g' hg' hG') hGG) _ hown hown'
    · exact h2 hs'
  · exact h1 hs

/-- If a bond changes status between two surfaces, one of its endpoint cubes has a changed spin. -/
theorem interfaceBond_status_change_endpoint (s f : Cube → Bool) (a b : Cube)
    (h : (s a ≠ s b ∧ ¬ (f a ≠ f b)) ∨ (f a ≠ f b ∧ ¬ (s a ≠ s b))) :
    s a ≠ f a ∨ s b ≠ f b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  rw [ha, hb] at h
  simp at h

end Change

section Disjoint

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
  (hM : M ∈ gammaCompatible n Θ₁ Θ₂)

/-- **The contact changes of distinct groups of one history are disjoint** (§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): a plaquette in both would have an endpoint cube changed by each of the two groups,
the same cube changed by both is excluded by `interfaceGroupSurface_changedCube_unique`, and two
different endpoints changed by different groups are bond-adjacent cubes, excluded by
`interfaceGroupCubeLocality`. -/
theorem interfaceGroupContactChange'_disjoint
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (g g' : Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))
    (hg : g ∈ interfaceHistoryGroups enlarge X) (hg' : g' ∈ interfaceHistoryGroups enlarge X)
    (hne : g ≠ g') :
    Disjoint (interfaceGroupContactChange' U hn M hM g)
      (interfaceGroupContactChange' U hn M hM g') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  obtain ⟨β, rfl⟩ := interfaceBondPlaquette_surjective U hn M hM p
  unfold interfaceGroupContactChange' at hp hp'
  simp only [Finset.mem_symmDiff, interfaceBondPlaquette_mem_contactFaces] at hp hp'
  obtain ⟨_, h2, h3⟩ := interfaceGroupCubeLocality enlarge X
  rcases interfaceBond_status_change_endpoint _ _ _ _ hp with hg1 | hg2 <;>
    rcases interfaceBond_status_change_endpoint _ _ _ _ hp' with hg1' | hg2'
  · exact interfaceGroupSurface_changedCube_unique enlarge X g g' hg hg' hne _ hg1 hg1'
  · exact h3 g hg g' hg' hne β ⟨hg1, hg2'⟩
  · exact h3 g' hg' g hg hne.symm β ⟨hg1', hg2⟩
  · exact interfaceGroupSurface_changedCube_unique enlarge X g g' hg hg' hne _ hg2 hg2'

end Disjoint

end
end TiltedIsing.Impl.Interface
