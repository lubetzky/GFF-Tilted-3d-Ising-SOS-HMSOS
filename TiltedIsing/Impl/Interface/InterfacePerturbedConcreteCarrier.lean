-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedFiniteSwitchCarrier
public import TiltedIsing.Impl.Interface.InterfacePerturbedCompleteLaw
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionGroupActivities
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionFiniteMarks
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetRoundTrip

/-! # The concrete group carrier of the perturbed interface histories

§4 [`sec:model-grassmann`] (the groups of a history are independently insertable and
deletable, `lem:interface-components`), Lemma 6.20 [`lem:interface-perturbed-positive-marks`] (marking) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. A complete
history `X` over the full reference patch is decomposed into its isolated base components, these are
regrouped by the enlargement, and the resulting complete geometric groups carry a Boltzmann weight
that is additive in the group energies. This file proves the energy additivity over the regrouped
groups and the finite marked-sum form of the relative weight. The contact toggle identity and the
complete-history weight in terms of the regrouped groups are in `InterfaceContactToggleLocality` and
`InterfaceGroupCubeLocality` (group change defined by the group's own composed interface).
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

/-- The group energies of the regrouped components of a finite family of atoms add up to the
sum of the atom energies: the groups partition the atoms (two successive overlap partitions). -/
theorem interfacePerturbedGroupEnergy_sum (S : Finset Atom) (enlarge : Finset Atom → Finset Face) :
    ∑ g ∈ interfacePerturbedRegroupedComponents S enlarge, interfacePerturbedGroupEnergy g =
      ∑ a ∈ S, interfaceProposedGroupEnergy a := by
  let Q := interfacePerturbedExpandedPattern (φ := φ) (hφ := hφ)
  have h1 : IsOverlapPartition Q S (interfacePerturbedExpandedComponents S) :=
    mixedComponents_isOverlapPartition Q S
  have h2 : IsOverlapPartition enlarge (interfacePerturbedExpandedComponents S)
      (interfacePerturbedRegroupedComponents S enlarge) :=
    mixedComponents_isOverlapPartition enlarge (interfacePerturbedExpandedComponents S)
  unfold interfacePerturbedGroupEnergy
  rw [← Finset.sum_biUnion]
  · congr 1
    rw [← Finset.biUnion_biUnion]
    exact interfacePerturbedRegroupedComponents_flatten S enlarge
  · intro g hg g' hg' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨B', hB', haB'⟩ := Finset.mem_biUnion.mp ha'
    have hBB : B ≠ B' := (h2.2.2 hg hg' hne B hB B' hB').1
    have hgsub : ∀ {G : Finset (Finset Atom)},
        G ∈ interfacePerturbedRegroupedComponents S enlarge →
          G ⊆ interfacePerturbedExpandedComponents S := by
      intro G hG
      obtain ⟨K, rfl⟩ := (mem_mixedComponents enlarge _ G).mp hG
      exact mixedComponent_subset enlarge _ K
    exact (h1.2.2 (hgsub hg hB) (hgsub hg' hB') hBB a haB a haB').1 rfl

/-- The regrouped complete geometric groups of a complete history over the full reference patch:
decompose the history into its isolated base components and regroup them (§4 [`sec:model-grassmann`]). -/
def interfaceHistoryGroups (enlarge : Finset Atom → Finset Face)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : Finset (Finset (Finset Atom)) :=
  interfacePerturbedRegroupedComponents
    (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) X
      (interfacePositiveBudget_historyFootprintsInReference X)).1 enlarge

/-- The excess of a complete history is the sum of the energies of its regrouped groups. -/
theorem interfaceHistory_excess_eq_groupEnergy_sum (enlarge : Finset Atom → Finset Face)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    X.excess = ∑ g ∈ interfaceHistoryGroups enlarge X, interfacePerturbedGroupEnergy g := by
  unfold interfaceHistoryGroups
  rw [interfacePerturbedGroupEnergy_sum]
  exact interfaceBudgetDecomposeCollection_energy _ X _

/-- A complete history is determined by its regrouped groups: the groups flatten to the atoms, and
the history is recovered from its isolated base components. -/
theorem interfaceHistoryGroups_injective (enlarge : Finset Atom → Finset Face) :
    Function.Injective (interfaceHistoryGroups (φ := φ) (hφ := hφ) enlarge) := by
  intro X Y h
  let P := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ
  have hS : (interfaceBudgetDecomposeCollection P X
      (interfacePositiveBudget_historyFootprintsInReference X)).1 =
      (interfaceBudgetDecomposeCollection P Y
        (interfacePositiveBudget_historyFootprintsInReference Y)).1 := by
    have hx := interfacePerturbedRegroupedComponents_flatten
      (interfaceBudgetDecomposeCollection P X
        (interfacePositiveBudget_historyFootprintsInReference X)).1 enlarge
    have hy := interfacePerturbedRegroupedComponents_flatten
      (interfaceBudgetDecomposeCollection P Y
        (interfacePositiveBudget_historyFootprintsInReference Y)).1 enlarge
    have h' := congrArg (fun G : Finset (Finset (Finset Atom)) => (G.biUnion id).biUnion id) h
    exact hx.symm.trans (h'.trans hy)
  have hXY : interfaceBudgetDecomposeCollection P X
      (interfacePositiveBudget_historyFootprintsInReference X) =
      interfaceBudgetDecomposeCollection P Y
        (interfacePositiveBudget_historyFootprintsInReference Y) := Subtype.ext hS
  calc X = interfaceBudgetComposeHistory P (interfaceBudgetDecomposeCollection P X
        (interfacePositiveBudget_historyFootprintsInReference X)) :=
        (interfaceBudgetComposeDecompose_history P X _).symm
    _ = interfaceBudgetComposeHistory P (interfaceBudgetDecomposeCollection P Y
        (interfacePositiveBudget_historyFootprintsInReference Y)) := by rw [hXY]
    _ = Y := interfaceBudgetComposeDecompose_history P Y _

section Marks

variable {C₀ : ℕ} (F : InterfaceContactFamily C₀) (β : ℝ) (w : Option F.Sector)

/-- The label restriction to a finite list `J` (together with `keep`). -/
def interfaceFiniteKeep (keep : F.Label w → Prop) (J : Finset (F.Label w)) : F.Label w → Prop :=
  fun x => keep x ∧ x ∈ J

/-- The finite sublist of the labels of `J` retained by `keep`. -/
def interfaceFiniteLabels (keep : F.Label w → Prop) (J : Finset (F.Label w)) :
    Finset (F.Label w) :=
  J.filter keep

/-- With the labels restricted to a finite list, the restricted contact energy is a finite sum
over the retained labels. -/
theorem restrictedContactEnergy_finiteKeep (keep : F.Label w → Prop) (J : Finset (F.Label w))
    (I : Finset (F.Plaquette w)) :
    restrictedContactEnergy F β w (interfaceFiniteKeep F w keep J) I =
      ∑ x ∈ interfaceFiniteLabels F w keep J, contactActivity F β w x * contactIndicator F w x I := by
  unfold restrictedContactEnergy
  rw [tsum_eq_sum (s := interfaceFiniteLabels F w keep J)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hk : interfaceFiniteKeep F w keep J x := by
      simp only [interfaceFiniteLabels, Finset.mem_filter] at hx
      exact ⟨hx.2, hx.1⟩
    simp [restrictedContactTerm, hk]
  · intro x hx
    have hk : ¬ interfaceFiniteKeep F w keep J x := by
      intro h
      exact hx (by simp only [interfaceFiniteLabels, Finset.mem_filter]; exact ⟨h.2, h.1⟩)
    simp [restrictedContactTerm, hk]

/-- The relative Boltzmann weight with the labels restricted to a finite list is a positive constant
(independent of the interface and of the excess) times the sum of the positive marked weights over
all subsets of the retained labels (the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`], `finite-list-marking`). -/
theorem interfacePerturbedRelativeHistoryWeight_finite_eq_marked_sum (keep : F.Label w → Prop)
    (J : Finset (F.Label w)) (I ref : Finset (F.Plaquette w)) (E : ℝ) :
    Real.exp (-β * E + (restrictedContactEnergy F β w (interfaceFiniteKeep F w keep J) I -
        restrictedContactEnergy F β w (interfaceFiniteKeep F w keep J) ref)) =
      ((∏ x ∈ interfaceFiniteLabels F w keep J, Real.exp (min (contactActivity F β w x) 0)) /
          Real.exp (∑ x ∈ interfaceFiniteLabels F w keep J,
            contactActivity F β w x * contactIndicator F w x ref)) *
        ∑ M ∈ (interfaceFiniteLabels F w keep J).powerset,
          interfacePerturbedPositiveMarkedHistoryWeight F β w I E M := by
  rw [restrictedContactEnergy_finiteKeep, restrictedContactEnergy_finiteKeep]
  have h := (interfacePerturbedPositiveMarks_finiteList F β w I (interfaceFiniteLabels F w keep J)
    E).2.1
  rw [show -β * E + (∑ x ∈ interfaceFiniteLabels F w keep J,
        contactActivity F β w x * contactIndicator F w x I -
      ∑ x ∈ interfaceFiniteLabels F w keep J,
        contactActivity F β w x * contactIndicator F w x ref) =
      (-β * E + ∑ x ∈ interfaceFiniteLabels F w keep J,
        contactActivity F β w x * contactIndicator F w x I) -
      ∑ x ∈ interfaceFiniteLabels F w keep J,
        contactActivity F β w x * contactIndicator F w x ref by ring,
    Real.exp_sub, h]
  ring

end Marks

end
end TiltedIsing.Impl.Interface

/-!
## Statement — concrete group carrier (§4 [`sec:model-grassmann`]; Lemma 6.20 [`lem:interface-perturbed-positive-marks`])

* `interfaceHistoryGroups enlarge X`: the complete geometric groups of a complete history over the
  full reference patch: decompose into isolated base components (`interfaceBudgetDecomposeCollection`)
  and regroup by `enlarge` (`interfacePerturbedRegroupedComponents`).
* `interfaceHistory_excess_eq_groupEnergy_sum` (PROVEN): the excess
  of a history is the sum of the energies of its groups. `interfaceHistoryGroups_injective` (PROVEN):
  the groups determine the history.
* `restrictedContactEnergy_finiteKeep` and `interfacePerturbedRelativeHistoryWeight_finite_eq_marked_sum`
  (PROVEN): with the labels restricted to a finite list `J` (`interfaceFiniteKeep`), the relative
  Boltzmann weight is a positive constant (independent of the interface and the excess) times the sum
  over subsets of the retained labels of the positive marked weights
  (`interfacePerturbedPositiveMarkedHistoryWeight`), by `interfacePerturbedPositiveMarks_finiteList`.
* The contact toggle identity, the group contact change and the weight identities in terms of regrouped
  groups were moved to `InterfaceContactToggleLocality` / `InterfaceGroupCubeLocality` (the earlier
  union-over-atoms change and its `..._of_toggle` consumers were removed: the union over atoms is not
  the change of a group).
-/
