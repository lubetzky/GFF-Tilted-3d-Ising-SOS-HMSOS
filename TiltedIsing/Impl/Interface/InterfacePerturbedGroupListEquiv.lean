-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedConcreteCarrier

/-! # Compatible lists of complete geometric groups and complete histories

§4 [`sec:model-grassmann`] (the proof of `prop:interface-perturbed-positive-completion`, on the depth restriction: "Deleting components preserves it, and disjoint admissible groups can be reinserted if each passes the test") and
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. A pairwise compatible (disjoint enlarged patterns) list of complete geometric groups,
each a regrouped component of some history, is the list of regrouped groups of one complete history.
Together with `interfaceHistoryGroups_injective` this identifies complete histories with the
compatible lists of genuine groups.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical symmDiff
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Face" => QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)

/-- The expanded pattern of an atom is nonempty (its assigned footprint is nonempty). -/
theorem interfacePerturbedExpandedPattern_nonempty (G : Atom) :
    (interfacePerturbedExpandedPattern G).Nonempty := by
  obtain ⟨q, hq⟩ := interfaceBudgetBaseFootprintComponents_nonempty G.history G.component
  exact ⟨_, Finset.mem_coe.mp (interfacePerturbedExpandedPattern_contains_old G ⟨q, hq, rfl⟩)⟩

/-- Regrouping the union of a pairwise compatible list of genuine groups returns the list: the
groups have disjoint enlarged patterns, so no overlap crosses two groups, and each group is
overlap-connected (§4 [`sec:model-grassmann`]). -/
theorem interfaceRegrouped_of_compatibleGroups (enlarge : Finset Atom → Finset Face)
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (L : Finset (Finset (Finset Atom)))
    (hL : ∀ g ∈ L, ∃ S0, g ∈ interfacePerturbedRegroupedComponents S0 enlarge)
    (hcomp : (L : Set (Finset (Finset Atom))).Pairwise (fun g g' =>
      Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))) :
    interfacePerturbedRegroupedComponents ((L.biUnion id).biUnion id) enlarge = L := by
  let Q := interfacePerturbedExpandedPattern (φ := φ) (hφ := hφ)
  let base : Finset (Finset Atom) := L.biUnion id
  let A : Finset Atom := base.biUnion id
  have hgsub : ∀ g ∈ L, ∃ S0, g ∈ mixedComponents enlarge (mixedComponents Q S0) ∧
      g ⊆ mixedComponents Q S0 := by
    intro g hg
    obtain ⟨S0, h0⟩ := hL g hg
    have h0' : g ∈ mixedComponents enlarge (mixedComponents Q S0) := h0
    refine ⟨S0, h0', ?_⟩
    obtain ⟨K, rfl⟩ := (mem_mixedComponents enlarge _ g).mp h0'
    exact mixedComponent_subset enlarge _ K
  have hcross : ∀ g ∈ L, ∀ g' ∈ L, g ≠ g' → ∀ B ∈ g, ∀ B' ∈ g',
      Disjoint (enlarge B) (enlarge B') := by
    intro g hg g' hg' hne B hB B' hB'
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    exact Finset.disjoint_left.mp (hcomp hg hg' hne)
      (Finset.mem_biUnion.mpr ⟨B, hB, hx⟩) (Finset.mem_biUnion.mpr ⟨B', hB', hx'⟩)
  have hQenl : ∀ B D, D ∈ B → Q D ⊆ enlarge B := fun B D hD =>
    (Finset.subset_biUnion_of_mem Q hD).trans (hcover B)
  have hbase : mixedComponents Q A = base := by
    refine (overlapPartition_unique Q A base ⟨rfl, ?_, ?_⟩).symm
    · intro B hB
      obtain ⟨g, hg, hBg⟩ := Finset.mem_biUnion.mp hB
      obtain ⟨S0, -, hsub⟩ := hgsub g hg
      exact (mixedComponents_isOverlapPartition Q S0).2.1 B (hsub hBg)
    · intro B hB B' hB' hne D hD E hE
      obtain ⟨g, hg, hBg⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hB)
      obtain ⟨g', hg', hBg'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hB')
      by_cases hgg : g = g'
      · subst hgg
        obtain ⟨S0, -, hsub⟩ := hgsub g hg
        exact (mixedComponents_isOverlapPartition Q S0).2.2 (hsub hBg) (hsub hBg') hne D hD E hE
      · have hdis : Disjoint (Q D) (Q E) :=
          Finset.disjoint_of_subset_left (hQenl B D hD)
            (Finset.disjoint_of_subset_right (hQenl B' E hE)
              (hcross g hg g' hg' hgg B hBg B' hBg'))
        refine ⟨?_, hdis⟩
        rintro rfl
        obtain ⟨x, hx⟩ := interfacePerturbedExpandedPattern_nonempty D
        exact Finset.disjoint_left.mp hdis hx hx
  unfold interfacePerturbedRegroupedComponents interfacePerturbedExpandedComponents
  change mixedComponents enlarge (mixedComponents Q A) = L
  rw [hbase]
  refine (overlapPartition_unique enlarge base L ⟨rfl, ?_, ?_⟩).symm
  · intro g hg
    obtain ⟨S0, h0, -⟩ := hgsub g hg
    exact (mixedComponents_isOverlapPartition enlarge (mixedComponents Q S0)).2.1 g h0
  · intro g hg g' hg' hne B hB B' hB'
    have hdis := hcross g hg g' hg' hne B hB B' hB'
    refine ⟨?_, hdis⟩
    rintro rfl
    obtain ⟨S0, -, hsub⟩ := hgsub g hg
    obtain ⟨D, hD⟩ := ((mixedComponents_isOverlapPartition Q S0).2.1 B (hsub hB)).1
    obtain ⟨x, hx⟩ := interfacePerturbedExpandedPattern_nonempty D
    exact Finset.disjoint_left.mp hdis (hQenl B D hD hx) (hQenl B D hD hx)

/-- Every pairwise compatible list of genuine complete geometric groups is the list of regrouped
groups of a complete history over the full reference patch (surjectivity of
`interfaceHistoryGroups` onto compatible lists; §4 [`sec:model-grassmann`]). -/
theorem interfaceHistory_of_compatibleGroups (enlarge : Finset Atom → Finset Face)
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (L : Finset (Finset (Finset Atom)))
    (hL : ∀ g ∈ L, ∃ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ, g ∈ interfaceHistoryGroups enlarge X)
    (hcomp : (L : Set (Finset (Finset Atom))).Pairwise (fun g g' =>
      Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g'))) :
    ∃ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ, interfaceHistoryGroups enlarge X = L := by
  let P := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ
  let Q := interfacePerturbedExpandedPattern (φ := φ) (hφ := hφ)
  let A : Finset Atom := (L.biUnion id).biUnion id
  have hL' : ∀ g ∈ L, ∃ S0, g ∈ interfacePerturbedRegroupedComponents S0 enlarge := fun g hg =>
    (hL g hg).elim fun X hX => ⟨_, hX⟩
  -- the atoms of a genuine group lie in the compatible collection of its history
  have hatoms : ∀ g ∈ L, ∃ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      g ∈ interfaceHistoryGroups enlarge X ∧
        g.biUnion id ⊆ (interfaceBudgetDecomposeCollection P X
          (interfacePositiveBudget_historyFootprintsInReference X)).1 := by
    intro g hg
    obtain ⟨X, hX⟩ := hL g hg
    refine ⟨X, hX, ?_⟩
    intro a ha
    rw [← interfacePerturbedRegroupedComponents_flatten
      (interfaceBudgetDecomposeCollection P X
        (interfacePositiveBudget_historyFootprintsInReference X)).1 enlarge]
    obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_biUnion.mpr ⟨g, hX, hB⟩, haB⟩
  have hcross : ∀ g ∈ L, ∀ g' ∈ L, g ≠ g' → ∀ B ∈ g, ∀ B' ∈ g',
      Disjoint (enlarge B) (enlarge B') := by
    intro g hg g' hg' hne B hB B' hB'
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    exact Finset.disjoint_left.mp (hcomp hg hg' hne)
      (Finset.mem_biUnion.mpr ⟨B, hB, hx⟩) (Finset.mem_biUnion.mpr ⟨B', hB', hx'⟩)
  have hQenl : ∀ B D, D ∈ B → Q D ⊆ enlarge B := fun B D hD =>
    (Finset.subset_biUnion_of_mem Q hD).trans (hcover B)
  have hfoot : ∀ (a : Atom) (B : Finset Atom), a ∈ B →
      interfaceBudgetComponentProjectedFootprint a ⊆ (enlarge B : Set Face) := fun a B haB =>
    (interfacePerturbedExpandedPattern_contains_old a).trans
      (by exact_mod_cast hQenl B a haB)
  have hS1 : ∀ a ∈ A, interfaceBudgetComponentProjectedFootprint a ⊆ (P : Set Face) := by
    intro a ha
    obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨g, hg, hBg⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨X, -, hsub⟩ := hatoms g hg
    exact (interfaceBudgetDecomposeCollection P X
      (interfacePositiveBudget_historyFootprintsInReference X)).2.1 a
      (hsub (Finset.mem_biUnion.mpr ⟨B, hBg, haB⟩))
  have hS2 : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
      Disjoint (interfaceBudgetComponentProjectedFootprint a)
        (interfaceBudgetComponentProjectedFootprint a') := by
    intro a ha a' ha' hne
    obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨g, hg, hBg⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨B', hB', haB'⟩ := Finset.mem_biUnion.mp ha'
    obtain ⟨g', hg', hBg'⟩ := Finset.mem_biUnion.mp hB'
    by_cases hgg : g = g'
    · subst hgg
      obtain ⟨X, -, hsub⟩ := hatoms g hg
      exact (interfaceBudgetDecomposeCollection P X
        (interfacePositiveBudget_historyFootprintsInReference X)).2.2 a
        (hsub (Finset.mem_biUnion.mpr ⟨B, hBg, haB⟩)) a'
        (hsub (Finset.mem_biUnion.mpr ⟨B', hBg', haB'⟩)) hne
    · refine Set.disjoint_left.mpr fun x hx hx' => ?_
      exact Finset.disjoint_left.mp (hcross g hg g' hg' hgg B hBg B' hBg')
        (Finset.mem_coe.mp (hfoot a B haB hx)) (Finset.mem_coe.mp (hfoot a' B' haB' hx'))
  let S : InterfaceCompatibleComponentCollection (φ := φ) (hφ := hφ) P := ⟨A, hS1, hS2⟩
  let e := interfaceBudgetCompatibleCollectionHistoryEquiv (φ := φ) (hφ := hφ) P
  refine ⟨(e S).1, ?_⟩
  have hback : interfaceBudgetDecomposeCollection P (e S).1 (e S).2 = S := e.left_inv S
  unfold interfaceHistoryGroups
  have hval := congrArg Subtype.val hback
  rw [show (interfaceBudgetDecomposeCollection P (e S).1
      (interfacePositiveBudget_historyFootprintsInReference (e S).1)).1 = A from hval]
  exact interfaceRegrouped_of_compatibleGroups enlarge hcover L hL' hcomp

/-- The regrouped groups of a history have pairwise disjoint enlarged patterns (they form a
compatible list; §4 [`sec:model-grassmann`]). -/
theorem interfaceHistoryGroups_pairwise_compatible (enlarge : Finset Atom → Finset Face)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    ((interfaceHistoryGroups enlarge X : Finset (Finset (Finset Atom))) :
        Set (Finset (Finset Atom))).Pairwise (fun g g' =>
      Disjoint (mixedFamilyPattern enlarge g) (mixedFamilyPattern enlarge g')) := by
  have h2 := mixedComponents_isOverlapPartition enlarge
    (interfacePerturbedExpandedComponents
      (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) X
        (interfacePositiveBudget_historyFootprintsInReference X)).1)
  intro g hg g' hg' hne
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨B', hB', hxB'⟩ := Finset.mem_biUnion.mp hx'
  exact Finset.disjoint_left.mp (h2.2.2 hg hg' hne B hB B' hB').2 hxB hxB'

end
end TiltedIsing.Impl.Interface

/-!
## Statement — compatible group lists and complete histories (§4 [`sec:model-grassmann`])

* `interfacePerturbedExpandedPattern_nonempty` (PROVEN): expanded patterns of atoms are nonempty.
* `interfaceRegrouped_of_compatibleGroups` (PROVEN): for `enlarge` containing the expanded pattern
  (`hcover`, part (i) of `InterfaceWitnessEnlargementSpec`) and a list `L` of genuine groups (each a
  regrouped component of some atom family) with pairwise disjoint enlarged patterns, regrouping the
  union of the atoms of `L` returns `L`.
* `interfaceHistory_of_compatibleGroups` (PROVEN): such a list `L` of groups that are regrouped
  groups of complete histories is `interfaceHistoryGroups enlarge X` for a complete history `X`.
* `interfaceHistoryGroups_pairwise_compatible` (PROVEN): the groups of one history have pairwise
  disjoint enlarged patterns. With `interfaceHistoryGroups_injective` this makes
  `X ↦ interfaceHistoryGroups enlarge X` a bijection of complete histories onto pairwise compatible
  lists of genuine groups.
-/
