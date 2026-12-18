-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWindowHistoryLocalization
public import TiltedIsing.Impl.Interface.InterfacePerturbedFootprintExpanded
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedRegrouped

/-! # Localization of isolated atoms in a window

For the anchoring argument in the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], the expanded footprint
bound suffices to localize each isolated history on the same box chart
used for the complete history. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}

/-- A complete history with all expanded footprints in the window localizes
on the window box chart. Use the first regrouping patterns as the enlargement
when applying the existing localization theorem. -/
theorem interfaceHistory_localized_window_box_of_expanded
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (L U : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, U j - L j ≤ ω) (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    (hWbox : ∀ q ∈ W, ∃ r ∈ orientedReferenceFaces φ.1, r.1.1 ∈ planarHistory_cubeBox L U ∧
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) r = q)
    (X : CompleteInterfaceHistory n a b φ hφ) (hX : X.ExpandedFootprintsIn (W : Set _)) :
    InterfaceHistoryLocalized X
      (interfaceWindowBoxChart n a b c hc hc1 ha hb L U ω hω0 hω hn) := by
  let e := interfaceBudgetCompatibleCollectionHistoryEquiv (φ := φ) (hφ := hφ) W
  let S := e.symm ⟨X, CompleteInterfaceHistory.FootprintsIn_of_expanded hX⟩
  have hS : (e S).1 = X := congrArg Subtype.val (e.apply_symm_apply _)
  have hatom : ∀ G ∈ S.1, interfacePerturbedExpandedPattern G ⊆ W := by
    have hs := (interfaceBudgetCollection_expanded_iff W S).mpr (hS.symm ▸ hX)
    intro G hG
    exact fun q hq => hs G hG (by
      change q ∈ (interfacePerturbedExpandedPattern G : Set _ ) at hq
      rwa [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset] at hq)
  let enlarge := mixedFamilyPattern (@interfacePerturbedExpandedPattern n a b φ hφ)
  let T : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W := ⟨S, by
    intro G hG q hq
    obtain ⟨B, hB, hqB⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨z, hz, hqz⟩ := Finset.mem_biUnion.mp hqB
    apply hatom z _ hqz
    rw [← interfacePerturbedRegroupedComponents_flatten S.1 enlarge]
    exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_biUnion.mpr ⟨G, hG, hB⟩, hz⟩⟩
  exact hS ▸ interfaceWindowHistory_localized_box c hc hc1 ha hb L U ω hω0 hω hn
    enlarge (fun _ => Finset.Subset.rfl) W hWbox T

/-- An isolated atom whose expanded pattern lies in the window already has
the box localization required by the actual atom chart swap. -/
theorem interfaceAtom_localized_window_box_of_expanded
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (L U : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, U j - L j ≤ ω) (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    (hWbox : ∀ q ∈ W, ∃ r ∈ orientedReferenceFaces φ.1, r.1.1 ∈ planarHistory_cubeBox L U ∧
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) r = q)
    (z : @InterfaceProposedGroupHistory n a b φ hφ)
    (hz : interfacePerturbedExpandedPattern z ⊆ W) :
    InterfaceHistoryLocalized z.history
      (interfaceWindowBoxChart n a b c hc hc1 ha hb L U ω hω0 hω hn) := by
  apply interfaceHistory_localized_window_box_of_expanded c hc hc1 ha hb L U ω hω0 hω hn W hWbox
  intro C
  have hC : C = z.component := by
    have hall := congrFun (interfaceProposedGroup_keep_eq_all z) C
    exact hall.mpr trivial
  subst C
  intro q hq
  change q ∈ W
  apply hz
  rw [interfacePerturbedExpandedPattern, Set.Finite.mem_toFinset]
  exact hq

/-- Each atom of an actual retained window history is localized on its
window box chart. -/
theorem interfaceWindowHistory_atoms_localized_box
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (L U : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, U j - L j ≤ ω) (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
    (enlarge : Finset (@InterfaceProposedGroupHistory n a b φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    (hWbox : ∀ q ∈ W, ∃ r ∈ orientedReferenceFaces φ.1, r.1.1 ∈ planarHistory_cubeBox L U ∧
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) r = q)
    (X : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W) :
    ∀ z ∈ X.1.1, InterfaceHistoryLocalized z.history
      (interfaceWindowBoxChart n a b c hc hc1 ha hb L U ω hω0 hω hn) := by
  intro z hz
  let e := interfaceBudgetCompatibleCollectionHistoryEquiv (φ := φ) (hφ := hφ) W
  have hatoms : interfaceHistoryAtoms (e X.1).1 = X.1.1 :=
    congrArg Subtype.val (e.left_inv X.1)
  exact interfaceAtom_localized_window_box_of_expanded c hc hc1 ha hb L U ω hω0 hω hn W hWbox z
    (interfaceWindowHistory_expandedPattern_subset enlarge hcover W X z (hatoms.symm ▸ hz))

end
end TiltedIsing.Impl.Interface
