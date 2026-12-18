-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasComponents
public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsChange
public import TiltedIsing.Impl.Interface.InterfaceFamilyCover

/-! # Changed contact faces of compatible gas components

§3.3.8 [`sec:interface-perturbed-absolute-history`] (the disjoint face changes of the components of a compatible family),
the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`] (`|R_X| <= C m_X` and the Mobius budget `3^{|R_X|} - 1`).

For a family `𝒳` of pairwise expanded-disjoint gas components (`InterfaceGasCompatible`) we build one
complete history `X` over the reference of `M` whose geometric groups (for the minimal enlargement, the
identity on expanded patterns) are exactly the singletons `{B}`, `B ∈ 𝒳`
(`interfaceGasHistory_exists`).  Consequently the contact planes changed by distinct components are disjoint
(`interfaceCompChange_disjoint`, from the cube-ownership argument of `interfaceGroupContactChange'_disjoint`),
the number of planes changed by one component is bounded by `4 |Q_B| + E_B`
(`interfaceCompChange_card_le`, from `interfaceGroupContactChange'_card_le`), and the toggled contact indicator
is unchanged by adjoining a component that changes no plane of the carrier of the label
(`interfaceCompContact_insert_of_disjoint`).  The finite Mobius inversion then gives the localized budget
`sum_{V ⊆ 𝒳} |D_X(V)| ≤ 3^{|R_X|} - 1 ≤ 3^{C_0 m_X}` supported on labels whose carrier meets a changed plane
(`interfaceCompMobius_absSum_le`).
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

/-- The minimal enlargement of an expanded component: its own expanded pattern. -/
def interfaceMinimalEnlargement : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂) :=
  mixedFamilyPattern interfacePerturbedExpandedPattern

theorem interfaceMinimalEnlargement_props :
    InterfaceEnlargementProps (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) (interfaceMinimalEnlargement M) where
  cover _ := le_rfl
  ref B q hq := by
    obtain ⟨G, -, hG⟩ := Finset.mem_biUnion.mp hq
    exact interfacePerturbedExpandedPattern_subset G (Finset.mem_coe.mpr hG)
  conn _ h := h

/-- **A compatible family of gas components is the family of geometric groups of one complete history.** -/
theorem interfaceGasHistory_exists (𝒳 : Finset (InterfaceGasComp M)) (h : InterfaceGasCompatible M 𝒳) :
    ∃ X : InterfaceHistoryOf M,
      interfaceHistoryGroups (interfaceMinimalEnlargement M) X =
        𝒳.image (fun B => ({B.1} : Finset (Finset (InterfaceAtomOf M)))) := by
  classical
  let P := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)
  let A := interfaceGasUnion M 𝒳
  have hS1 : ∀ G ∈ A, interfaceBudgetComponentProjectedFootprint G ⊆ (P : Set _) := by
    intro G hG q hq
    rw [interfacePositiveBudgetReferencePatch_coe]
    exact interfacePerturbedExpandedPattern_subset G (interfacePerturbedExpandedPattern_contains_old G hq)
  have hS2 : ∀ G ∈ A, ∀ H ∈ A, G ≠ H →
      Disjoint (interfaceBudgetComponentProjectedFootprint G)
        (interfaceBudgetComponentProjectedFootprint H) := by
    intro G hG H hH hne
    obtain ⟨B, hB, hGB⟩ := Finset.mem_biUnion.mp hG
    obtain ⟨B', hB', hHB'⟩ := Finset.mem_biUnion.mp hH
    by_cases hBB : B = B'
    · subst hBB
      exact B.2.2.1 G hGB H hHB' hne
    · have hd := h B hB B' hB' hBB
      have hG1 := interfacePerturbedExpandedPattern_contains_old G
      have hH1 := interfacePerturbedExpandedPattern_contains_old H
      rw [Set.disjoint_left]
      intro q hqG hqH
      have h1 : q ∈ interfaceExpandedComponentPattern M B.1 :=
        Finset.mem_biUnion.mpr ⟨G, hGB, Finset.mem_coe.mp (hG1 hqG)⟩
      have h2 : q ∈ interfaceExpandedComponentPattern M B'.1 :=
        Finset.mem_biUnion.mpr ⟨H, hHB', Finset.mem_coe.mp (hH1 hqH)⟩
      exact Finset.disjoint_left.mp hd h1 h2
  let S : InterfaceCompatibleComponentCollection (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) P := ⟨A, hS1, hS2⟩
  let e := interfaceBudgetCompatibleCollectionHistoryEquiv (φ := interfaceReferenceSurface M)
    (hφ := sosPhysicalImageReference_monotone M) P
  refine ⟨(e S).1, ?_⟩
  have hback : interfaceBudgetDecomposeCollection P (e S).1 (e S).2 = S := e.left_inv S
  unfold interfaceHistoryGroups
  have hval := congrArg Subtype.val hback
  rw [show (interfaceBudgetDecomposeCollection P (e S).1
      (interfacePositiveBudget_historyFootprintsInReference (e S).1)).1 = A from hval]
  unfold interfacePerturbedRegroupedComponents
  rw [interfaceGasUnion_expandedComponents M 𝒳 h]
  refine (overlapPartition_unique (interfaceMinimalEnlargement M) (𝒳.image Subtype.val)
    (𝒳.image (fun B => ({B.1} : Finset (Finset (InterfaceAtomOf M))))) ⟨?_, ?_, ?_⟩).symm
  · ext a
    simp
  · intro g hg
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨B.1, by simp⟩⟩⟩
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
    subst hD hE
    have hBB : B ≠ B' := fun e' => hne (by rw [e'])
    exact ⟨fun e' => hBB (Subtype.ext e'), h B hB B' hB' hBB⟩

/-- The contact planes changed by one gas component. -/
theorem interfaceCompChange_disjoint (𝒳 : Finset (InterfaceGasComp M)) (h : InterfaceGasCompatible M 𝒳) :
    ∀ B ∈ 𝒳, ∀ B' ∈ 𝒳, B ≠ B' →
      Disjoint (interfaceCompChange U hn M B) (interfaceCompChange U hn M B') := by
  intro B hB B' hB' hne
  obtain ⟨X, hX⟩ := interfaceGasHistory_exists M 𝒳 h
  have hg : ({B.1} : Finset (Finset (InterfaceAtomOf M))) ∈
      interfaceHistoryGroups (interfaceMinimalEnlargement M) X := by
    rw [hX]; exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
  have hg' : ({B'.1} : Finset (Finset (InterfaceAtomOf M))) ∈
      interfaceHistoryGroups (interfaceMinimalEnlargement M) X := by
    rw [hX]; exact Finset.mem_image.mpr ⟨B', hB', rfl⟩
  have hne' : ({B.1} : Finset (Finset (InterfaceAtomOf M))) ≠ {B'.1} := by
    intro e
    exact hne (Subtype.ext (Finset.singleton_injective e))
  exact interfaceGroupContactChange'_disjoint U hn M.1 M.2 (interfaceMinimalEnlargement M) X _ _
    hg hg' hne'

/-- **The number of contact planes changed by one gas component** ( for a single block):
`|change(B)| ≤ 4 |Q_B| + E_B`. -/
theorem interfaceCompChange_card_le (B : InterfaceGasComp M) :
    ((interfaceCompChange U hn M B).card : ℝ) ≤
      4 * ((interfaceExpandedComponentPattern M B.1).card : ℝ) +
        interfaceExpandedComponentExcess M B.1 := by
  classical
  have h1 : InterfaceGasCompatible M ({B} : Finset (InterfaceGasComp M)) := by
    intro B₁ h₁ B₂ h₂ hne
    simp only [Finset.mem_singleton] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hne
  obtain ⟨X, hX⟩ := interfaceGasHistory_exists M {B} h1
  have hg : ({B.1} : Finset (Finset (InterfaceAtomOf M))) ∈
      interfaceHistoryGroups (interfaceMinimalEnlargement M) X := by
    rw [hX]; simp
  have hc := interfaceGroupContactChange'_card_le U hn M.1 M.2
    (interfaceMinimalEnlargement_props M) X hg
  have hpat : TiltedIsing.Impl.Sos.EnlargedGas.mixedFamilyPattern (interfaceMinimalEnlargement M) ({B.1} : Finset (Finset (InterfaceAtomOf M))) =
      interfaceExpandedComponentPattern M B.1 := by
    unfold TiltedIsing.Impl.Sos.EnlargedGas.mixedFamilyPattern interfaceMinimalEnlargement
      interfaceExpandedComponentPattern
    rw [Finset.singleton_biUnion]
  have hen : interfacePerturbedGroupEnergy ({B.1} : Finset (Finset (InterfaceAtomOf M))) =
      interfaceExpandedComponentExcess M B.1 := by
    unfold interfacePerturbedGroupEnergy interfaceExpandedComponentExcess
    rw [Finset.singleton_biUnion]
    rfl
  rw [hpat, hen] at hc
  have hfp := interfaceFaceFootprint_card_of_reference (sosPhysicalImageReference_monotone M)
    (P := interfaceExpandedComponentPattern M B.1) (fun q hq => by
      obtain ⟨G, -, hG⟩ := Finset.mem_biUnion.mp hq
      exact interfacePerturbedExpandedPattern_subset G (Finset.mem_coe.mpr hG))
  rw [hfp] at hc
  push_cast at hc
  show ((interfaceGroupContactChange' U hn M.1 M.2 ({B.1} : Finset (Finset (InterfaceAtomOf M)))).card : ℝ) ≤ _
  linarith

end

end TiltedIsing.Impl.Interface
