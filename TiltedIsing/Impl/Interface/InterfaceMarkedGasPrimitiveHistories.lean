-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasChange
public import TiltedIsing.Impl.Interface.InterfaceGroupCubeLocality
import Mathlib.Tactic

/-! # Complete histories are the compatible families of gas components

§3.3.8 [`sec:interface-perturbed-absolute-history`] (expanded components; the perturbed fiber is "the sum over histories of expanded components decorated by finite multisets of contact marks"), Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`] (the groups of a history, independently insertable and
deletable).

Every complete history over the reference of a physical tiling `M` is determined by, and determines, the
family `𝒳` of its expanded components (the geometric groups for the minimal enlargement are exactly the
singletons `{B}`, `B ∈ 𝒳`).  We construct the equivalence
`interfaceGasFamilyHistoryEquiv : {𝒳 // InterfaceGasCompatible M 𝒳} ≃ InterfaceHistoryOf M` and prove

* `interfaceGasFamilyHistory_excess`: the excess of the history is `∑_{B ∈ 𝒳} E_B`;
* `interfaceGasFamilyHistory_contactFaces`: the physical contact faces of the history are the toggle
  `interfaceCompToggled 𝒳` of the reference contact faces by the changes of the components of `𝒳`
  (the corrected toggle identity `interfaceContactToggleIdentity'`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- Compatible families of gas components. -/
abbrev InterfaceGasFamily : Type := {𝒳 : Finset (InterfaceGasComp M) // InterfaceGasCompatible M 𝒳}

/-- **The minimal regrouping of a set of atoms is the set of its expanded components, each a singleton
group** (the groups of a history for the minimal enlargement, §4 [`sec:model-grassmann`]). -/
theorem interfaceRegrouped_minimal (S : Finset (InterfaceAtomOf M)) :
    interfacePerturbedRegroupedComponents S (interfaceMinimalEnlargement M) =
      (interfacePerturbedExpandedComponents S).image
        (fun B => ({B} : Finset (Finset (InterfaceAtomOf M)))) := by
  classical
  unfold interfacePerturbedRegroupedComponents
  have hP := mixedComponents_isOverlapPartition (interfacePerturbedExpandedPattern (φ := interfaceReferenceSurface M)
    (hφ := sosPhysicalImageReference_monotone M)) S
  refine (overlapPartition_unique (interfaceMinimalEnlargement M) (interfacePerturbedExpandedComponents S)
    ((interfacePerturbedExpandedComponents S).image
      (fun B => ({B} : Finset (Finset (InterfaceAtomOf M))))) ⟨?_, ?_, ?_⟩).symm
  · ext a
    simp
  · intro g hg
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨B, by simp⟩⟩⟩
    have : u = v := by
      apply Subtype.ext
      have hu := u.2
      have hv := v.2
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
      rw [hu, hv]
    rw [this]
  · intro g hg g' hg' hne D hD E hE
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg')
    simp only [Finset.mem_singleton] at hD hE
    rw [hD, hE]
    have hBB : B ≠ B' := fun e' => hne (by rw [e'])
    refine ⟨fun e' => hBB e', ?_⟩
    have h2 := hP.2.2 (Finset.mem_coe.mpr hB) (Finset.mem_coe.mpr hB') hBB
    refine Finset.disjoint_left.mpr fun q hq hq' => ?_
    obtain ⟨G, hG, hqG⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨G', hG', hqG'⟩ := Finset.mem_biUnion.mp hq'
    exact Finset.disjoint_left.mp (h2 G hG G' hG').2 hqG hqG'

/-- A block of the expanded overlap partition of a compatible set of atoms is a gas component. -/
theorem interfaceExpandedComponent_gas (S : Finset (InterfaceAtomOf M)) (hS : InterfaceAtomsCompatible S)
    (B : Finset (InterfaceAtomOf M)) (hB : B ∈ interfacePerturbedExpandedComponents S) :
    B.Nonempty ∧ InterfaceAtomsCompatible B ∧ interfacePerturbedExpandedComponents B = {B} := by
  classical
  have hP := mixedComponents_isOverlapPartition (interfacePerturbedExpandedPattern (φ := interfaceReferenceSurface M)
    (hφ := sosPhysicalImageReference_monotone M)) S
  have hBS : B ⊆ S := by
    intro a ha
    rw [← hP.1]
    exact Finset.mem_biUnion.mpr ⟨B, hB, ha⟩
  refine ⟨(hP.2.1 B hB).1, hS.mono hBS, ?_⟩
  unfold interfacePerturbedExpandedComponents
  refine (overlapPartition_unique _ B {B} ⟨by simp, ?_, ?_⟩).symm
  · intro B' hB'
    rw [Finset.mem_singleton] at hB'
    rw [hB']
    exact hP.2.1 B hB
  · intro B₁ h₁ B₂ h₂ hne
    exact absurd ((Finset.mem_singleton.mp (Finset.mem_coe.mp h₁)).trans
      (Finset.mem_singleton.mp (Finset.mem_coe.mp h₂)).symm) hne

/-- The history attached to a compatible family of gas components. -/
def interfaceGasFamilyHistory (𝒳 : InterfaceGasFamily M) : InterfaceHistoryOf M :=
  Classical.choose (interfaceGasHistory_exists M 𝒳.1 𝒳.2)

theorem interfaceGasFamilyHistory_groups (𝒳 : InterfaceGasFamily M) :
    interfaceHistoryGroups (interfaceMinimalEnlargement M) (interfaceGasFamilyHistory M 𝒳) =
      𝒳.1.image (fun B => ({B.1} : Finset (Finset (InterfaceAtomOf M)))) :=
  Classical.choose_spec (interfaceGasHistory_exists M 𝒳.1 𝒳.2)

theorem interfaceGasFamilyHistory_injective : Function.Injective (interfaceGasFamilyHistory M) := by
  intro 𝒳 𝒴 h
  have h1 := interfaceGasFamilyHistory_groups M 𝒳
  have h2 := interfaceGasFamilyHistory_groups M 𝒴
  rw [h] at h1
  have himg := h1.symm.trans h2
  apply Subtype.ext
  refine Finset.image_injective (f := fun B : InterfaceGasComp M =>
    ({B.1} : Finset (Finset (InterfaceAtomOf M)))) ?_ himg
  intro B B' hBB
  exact Subtype.ext (Finset.singleton_injective hBB)

theorem interfaceGasFamilyHistory_surjective : Function.Surjective (interfaceGasFamilyHistory M) := by
  classical
  intro X
  let P := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)
  let Sc := interfaceBudgetDecomposeCollection P X (interfacePositiveBudget_historyFootprintsInReference X)
  let S : Finset (InterfaceAtomOf M) := Sc.1
  have hS : InterfaceAtomsCompatible S := Sc.2.2
  have hP := mixedComponents_isOverlapPartition (interfacePerturbedExpandedPattern (φ := interfaceReferenceSurface M)
    (hφ := sosPhysicalImageReference_monotone M)) S
  let pr : Finset (InterfaceAtomOf M) → Prop := fun B =>
    B.Nonempty ∧ InterfaceAtomsCompatible B ∧ interfacePerturbedExpandedComponents B = {B}
  let 𝒳 : Finset (InterfaceGasComp M) := (interfacePerturbedExpandedComponents S).subtype pr
  have h𝒳img : 𝒳.image Subtype.val = interfacePerturbedExpandedComponents S := by
    ext B
    simp only [𝒳, Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨B', hB', rfl⟩
      exact hB'
    · intro hB
      exact ⟨⟨B, interfaceExpandedComponent_gas M S hS B hB⟩, hB, rfl⟩
  have hcompat : InterfaceGasCompatible M 𝒳 := by
    intro B hB B' hB' hne
    have hBE : B.1 ∈ interfacePerturbedExpandedComponents S := Finset.mem_subtype.mp hB
    have hBE' : B'.1 ∈ interfacePerturbedExpandedComponents S := Finset.mem_subtype.mp hB'
    have hne' : B.1 ≠ B'.1 := fun e => hne (Subtype.ext e)
    have h2 := hP.2.2 (Finset.mem_coe.mpr hBE) (Finset.mem_coe.mpr hBE') hne'
    refine Finset.disjoint_left.mpr fun q hq hq' => ?_
    obtain ⟨G, hG, hqG⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨G', hG', hqG'⟩ := Finset.mem_biUnion.mp hq'
    exact Finset.disjoint_left.mp (h2 G hG G' hG').2 hqG hqG'
  refine ⟨⟨𝒳, hcompat⟩, ?_⟩
  refine interfaceHistoryGroups_injective (interfaceMinimalEnlargement M) ?_
  rw [interfaceGasFamilyHistory_groups]
  show _ = interfacePerturbedRegroupedComponents S (interfaceMinimalEnlargement M)
  rw [interfaceRegrouped_minimal, ← h𝒳img, Finset.image_image]
  rfl

/-- **Complete histories are the compatible families of gas components.** -/
def interfaceGasFamilyHistoryEquiv : InterfaceGasFamily M ≃ InterfaceHistoryOf M :=
  Equiv.ofBijective (interfaceGasFamilyHistory M)
    ⟨interfaceGasFamilyHistory_injective M, interfaceGasFamilyHistory_surjective M⟩

/-- The excess of the history of a family of gas components is the sum of the excesses of the components. -/
theorem interfaceGasFamilyHistory_excess (𝒳 : InterfaceGasFamily M) :
    (interfaceGasFamilyHistory M 𝒳).excess = ∑ B ∈ 𝒳.1, interfaceExpandedComponentExcess M B.1 := by
  classical
  rw [interfaceHistory_excess_eq_groupEnergy_sum (interfaceMinimalEnlargement M),
    interfaceGasFamilyHistory_groups, Finset.sum_image]
  · refine Finset.sum_congr rfl fun B _ => ?_
    unfold interfacePerturbedGroupEnergy interfaceExpandedComponentExcess
    rw [Finset.singleton_biUnion]
    rfl
  · intro B _ B' _ hBB
    exact Subtype.ext (Finset.singleton_injective hBB)

/-- **The contact faces of the history of a family are the toggle of the reference contact faces by the
changes of its components** (the corrected toggle identity, §3.3.8 [`sec:interface-perturbed-absolute-history`]; §4 [`sec:model-grassmann`]). -/
theorem interfaceGasFamilyHistory_contactFaces (𝒳 : InterfaceGasFamily M) :
    interfacePhysicalContactFaces U hn M.1 M.2 (interfaceGasFamilyHistory M 𝒳).periodicInterface =
      interfaceCompToggled U hn M 𝒳.1 := by
  classical
  have h := interfaceContactToggleIdentity' U hn M.1 M.2 (interfaceMinimalEnlargement M)
    (interfaceGasFamilyHistory M 𝒳)
  rw [h, interfaceGasFamilyHistory_groups]
  unfold interfacePerturbedToggleFaces interfaceCompToggled
  rw [Finset.image_biUnion]
  rfl

end
end TiltedIsing.Impl.Interface

/-!
## Statement

* Source: §3.3.8 [`sec:interface-perturbed-absolute-history`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
* `interfaceGasFamilyHistoryEquiv M : {𝒳 // InterfaceGasCompatible M 𝒳} ≃ InterfaceHistoryOf M`: the complete
  histories over the reference of the physical tiling `M` are in bijection with the families of pairwise
  expanded-disjoint gas components; the history of `𝒳` has geometric groups `{B}`, `B ∈ 𝒳` (minimal enlargement).
  No premise.  PROVEN.
* `interfaceGasFamilyHistory_excess`: `E(X_𝒳) = ∑_{B ∈ 𝒳} E_B`.  PROVEN.
* `interfaceGasFamilyHistory_contactFaces U hn M 𝒳`: `contactFaces(X_𝒳) = interfaceCompToggled 𝒳`
  (reference contact faces toggled by the planes changed by the components).  PROVEN.
-/
