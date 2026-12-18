-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceThirdStageAnchoring
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernel

/-! # Every window history is localized on a box chart (`hloc`)

The proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (anchoring, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]),
as used by Corollary 6.14 [`cor:history-joint-diagonal`] (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: the window is a ball `B(o, r)` with
`r ≤ c_* n`, covered by a coordinate box of width `O(r)`).

`interfaceWindowHistory_localized` discharges the hypothesis `hloc` of
`interfacePerturbedPlanarAnchoredHistoryIdentification_of_lift`: for a window `W` of faces each the quotient of a
reference face based in a coordinate box `[L, U]` of widths at most `ω` with `4 ω + 16 < c n`, and an enlargement
whose clause `cover` holds (`mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B`, the clause
`InterfaceEnlargementProps.cover`), every window history is localized on the box chart of the enlarged box
`[L', U']` (vertical coordinate enlarged by `ω + 1`).

Assembled from: the lower localization `interfaceWindow_lower_localization` (PROVEN), the third-stage anchoring
`interfaceThirdStage_localized` (PROVEN), and the box chart `interfaceBoxChart` (PROVEN).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- **Every atom of a window history has its expanded pattern in the window**, provided the enlargement
contains the expanded patterns (`cover`): the atom lies in an expanded component `B` of a final group `g`, and
`expandedPattern atom ⊆ pattern B ⊆ enlarge B ⊆ pattern g ⊆ W`. -/
theorem interfaceWindowHistory_expandedPattern_subset
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W) :
    ∀ G ∈ interfaceHistoryAtoms (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1,
      interfacePerturbedExpandedPattern G ⊆ W := by
  intro G hG
  have hatoms : interfaceHistoryAtoms (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 =
      X.1.1 := congrArg Subtype.val ((interfaceBudgetCompatibleCollectionHistoryEquiv W).left_inv X.1)
  rw [hatoms, ← interfacePerturbedRegroupedComponents_flatten X.1.1 enlarge] at hG
  obtain ⟨B, hB, hGB⟩ := Finset.mem_biUnion.mp hG
  obtain ⟨g, hg, hBg⟩ := Finset.mem_biUnion.mp hB
  have h1 : interfacePerturbedExpandedPattern G ⊆
      mixedFamilyPattern interfacePerturbedExpandedPattern B :=
    Finset.subset_biUnion_of_mem interfacePerturbedExpandedPattern hGB
  have h2 : enlarge B ⊆ mixedFamilyPattern enlarge g :=
    Finset.subset_biUnion_of_mem enlarge hBg
  exact (h1.trans (hcover B)).trans (h2.trans (X.2 g hg))

/-- The vertical enlargement of a box of widths at most `ω` has widths at most `3 ω + 2`. -/
theorem interfaceEnlargedBox_width (L U : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, U j - L j ≤ ω) :
    ∀ j, ((interfaceBoxUpper U ω j - interfaceBoxLower L ω j : ℤ) : ℝ) ≤ (((3 * ω + 2 : ℤ)) : ℝ) := by
  intro j
  have hj : interfaceBoxUpper U ω j - interfaceBoxLower L ω j ≤ 3 * ω + 2 := by
    fin_cases j
    · show interfaceBoxUpper U ω 0 - interfaceBoxLower L ω 0 ≤ 3 * ω + 2
      rw [interfaceBoxLower_zero, interfaceBoxUpper_zero]; have := hω 0; omega
    · show interfaceBoxUpper U ω 1 - interfaceBoxLower L ω 1 ≤ 3 * ω + 2
      rw [interfaceBoxLower_one, interfaceBoxUpper_one]; have := hω 1; omega
    · show interfaceBoxUpper U ω 2 - interfaceBoxLower L ω 2 ≤ 3 * ω + 2
      rw [interfaceBoxLower_two, interfaceBoxUpper_two]; have := hω 2; omega
  exact_mod_cast hj

/-- The smallness `4 ω + 16 < c n` gives the chart constant `w + 14 < c n` for `w = 3 ω + 2`. -/
theorem interfaceEnlargedBox_small (c : ℝ) (n : ℕ+) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ)) : (((3 * ω + 2 : ℤ)) : ℝ) + 14 < c * (n : ℝ) := by
  have hω0R : (0 : ℝ) ≤ ω := by exact_mod_cast hω0
  push_cast
  linarith

/-- **The copying chart of the window of faces** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the box chart of the
vertical enlargement `[L', U']` of the coordinate box `[L, U]`. -/
def interfaceWindowBoxChart (n Θ₁ Θ₂ : ℕ+) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hθ₁ : c * (n : ℝ) ≤ Θ₁) (hθ₂ : c * (n : ℝ) ≤ Θ₂) (L U : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, U j - L j ≤ ω) (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ)) :
    InterfaceHistoryChart n Θ₁ Θ₂ :=
  interfaceBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ (interfaceBoxLower L ω) (interfaceBoxUpper U ω)
    (((3 * ω + 2 : ℤ)) : ℝ) (interfaceEnlargedBox_width L U ω hω0 hω)
    (interfaceEnlargedBox_small c n ω hω0 hn)

/-- **`hloc` for window histories** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).  Fix a torus with `c n ≤ Θ₁, Θ₂`, a coordinate box
`[L, U]` of widths at most `ω ≥ 0` with `4 ω + 16 < c n`, an enlargement satisfying the `cover` clause, and a
window `W` of faces each the quotient of a reference face based in the box.  Every window history is localized on
the chart `interfaceWindowBoxChart`, whose sheet is the box window of the enlarged box `[L', U']` (the vertical
coordinate of `[L, U]` enlarged by `ω + 1`, of widths at most `3 ω + 2`). -/
theorem interfaceWindowHistory_localized_box (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hθ₁ : c * (n : ℝ) ≤ Θ₁) (hθ₂ : c * (n : ℝ) ≤ Θ₂) (L U : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, U j - L j ≤ ω) (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWbox : ∀ q ∈ W, ∃ r ∈ orientedReferenceFaces φ.1, r.1.1 ∈ planarHistory_cubeBox L U ∧
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = q)
    (X : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W) :
    InterfaceHistoryLocalized (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1
      (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U ω hω0 hω hn) := by
  have hω0R : (0 : ℝ) ≤ ω := by exact_mod_cast hω0
  have hcn : c * (n : ℝ) ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  have hnZ : 4 * ω + 12 < ((n : ℕ) : ℤ) := by
    have : (4 * ω + 12 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hwR : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ (ω : ℝ) := fun j => by exact_mod_cast hω j
  let K := (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1
  have hK : K.FootprintsIn (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :=
    (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).2
  -- faces of the box
  let A := planarHistory_windowFaceMask φ.1 (planarHistory_cubeBox L U)
  have hAmem (q : OrientedReferenceFace) : q ∈ A ↔
      q.1.1 ∈ planarHistory_cubeBox L U ∧ q ∈ orientedReferenceFaces φ.1 :=
    planarHistory_mem_windowFaceMask _ _ q
  have hWA : ∀ w ∈ W, ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = w := by
    intro q hq
    obtain ⟨r, hr, hrb, hrq⟩ := hWbox q hq
    exact ⟨r, (hAmem r).mpr ⟨hrb, hr⟩, hrq⟩
  have hbox : ∀ q ∈ A, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j :=
    fun q hq j => (planarHistory_mem_cubeBox L U q.1.1).mp ((hAmem q).mp hq).1 j
  -- lower stages
  have hlow := interfaceWindow_lower_localization (φ := φ) (hφ := hφ) A
    (fun q hq => ((hAmem q).mp hq).2) L U hbox
    (fun i => interfaceBox_transverseEmbedding n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U (ω : ℝ) hwR
      (by linarith) (i.castAdd 1)) W hWA K hK
  -- the third stage
  have H : InterfaceAnchorHyp K A L U :=
    ⟨fun q hq => ((hAmem q).mp hq).2, hbox,
      fun d hd q hq => hWA _ (interface_verticalFootprint_window K W hK d hd hq),
      interfaceBox_transverseEmbedding n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U (ω : ℝ) hwR
        (by linarith) 2⟩
  have h3 := interfaceThirdStage_localized H ω hω hnZ (fun x hx => (hlow x hx).2) W hWA
    (interfaceWindowHistory_expandedPattern_subset enlarge hcover W X)
  -- the localization on the enlarged box
  have hcb : ∀ x : Cube, x ∈ planarHistory_cubeBox L U →
      x ∈ planarHistory_cubeBox (interfaceBoxLower L ω) (interfaceBoxUpper U ω) := by
    intro x hx
    rw [planarHistory_mem_cubeBox] at hx ⊢
    intro j
    have := hx j
    have hl : interfaceBoxLower L ω j ≤ L j := by
      fin_cases j
      · show interfaceBoxLower L ω 0 ≤ L 0
        rw [interfaceBoxLower_zero]
      · show interfaceBoxLower L ω 1 ≤ L 1
        rw [interfaceBoxLower_one]
      · show interfaceBoxLower L ω 2 ≤ L 2
        rw [interfaceBoxLower_two]; omega
    have hu : U j ≤ interfaceBoxUpper U ω j := by
      fin_cases j
      · show U 0 ≤ interfaceBoxUpper U ω 0
        rw [interfaceBoxUpper_zero]
      · show U 1 ≤ interfaceBoxUpper U ω 1
        rw [interfaceBoxUpper_one]
      · show U 2 ≤ interfaceBoxUpper U ω 2
        rw [interfaceBoxUpper_two]; omega
    omega
  exact interfaceWindow_localized_of_thirdStage c hc hc1 hθ₁ hθ₂ (interfaceBoxLower L ω)
    (interfaceBoxUpper U ω) (((3 * ω + 2 : ℤ)) : ℝ) (interfaceEnlargedBox_width L U ω hω0 hω)
    (interfaceEnlargedBox_small c n ω hω0 hn) W
    (fun q hq => by
      obtain ⟨r, hr, hrb, hrq⟩ := hWbox q hq
      exact ⟨r, hr, hcb _ hrb, hrq⟩) K hK h3

/-- **`hloc` for window histories, existential form**: the chart and its sheet. -/
theorem interfaceWindowHistory_localized (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hθ₁ : c * (n : ℝ) ≤ Θ₁) (hθ₂ : c * (n : ℝ) ≤ Θ₂) (L U : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, U j - L j ≤ ω) (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWbox : ∀ q ∈ W, ∃ r ∈ orientedReferenceFaces φ.1, r.1.1 ∈ planarHistory_cubeBox L U ∧
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = q) :
    ∃ ch : InterfaceHistoryChart n Θ₁ Θ₂,
      ch.W = planarHistory_boxWindow (interfaceBoxLower L ω) (interfaceBoxUpper U ω) ∧
      ∀ X : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W,
        InterfaceHistoryLocalized
          (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 ch :=
  ⟨interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U ω hω0 hω hn, rfl,
    fun X => interfaceWindowHistory_localized_box c hc hc1 hθ₁ hθ₂ L U ω hω0 hω hn enlarge hcover
      W hWbox X⟩

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceWindowHistory_localized_box`, `interfaceWindowHistory_localized`

Source: `lem:interface-perturbed-anchored-lifting` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]), anchoring the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; its use in
Corollary 6.14 [`cor:history-joint-diagonal`] (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], the window `B(o, r)` with `r ≤ c_* n`).
Lean: a torus with `c n ≤ Θ₁, Θ₂` (`0 < c ≤ 1`), a coordinate box `[L, U]` of widths at most `ω ≥ 0`, with
`4 ω + 16 < c n` (`hn`), an enlargement `enlarge` satisfying `cover` (`hcover`; the first field of
`InterfaceEnlargementProps`, which holds for the enlargement by `interfaceWitnessEnlargement_cover`), a window `W` each
of whose faces is the quotient of a reference face based in the box (`hWbox`). Conclusion (`_box`): every window history is localized on the explicit chart `interfaceWindowBoxChart` (`interfaceBoxChart` of the enlarged
box); (`interfaceWindowHistory_localized`, existential form): a chart `ch` of the
`InterfaceHistoryChart` structure with sheet `ch.W = planarHistory_boxWindow L' U'`, where `L'`, `U'` enlarge the
vertical coordinate of `[L, U]` by `ω + 1` (`interfaceBoxLower`, `interfaceBoxUpper`; widths at most `3 ω + 2`),
such that every window history `X: InterfacePerturbedWindowHistories enlarge W` is localized on `ch`:
`InterfaceHistoryLocalized (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 ch` (the `hloc` of
`interfacePerturbedPlanarAnchoredHistoryIdentification_of_lift`). Quantifier order: torus, constants, box,
enlargement, window, then `∃ ch ∀ X`. Constants: `ω` (box width), the smallness `4 ω + 16 < c n` — in the
source `r ≤ c_* n` with `c_*` small supplies it for a box of width `ω = O(r)`. Premises and where discharged: none
beyond the displayed; `hcover` is the `cover` clause of the enlargement (`interfaceWitnessEnlargement_cover`), `hWbox` is the window geometry that the consumer supplies. This is the
`hloc` ingredient, not by itself the source lemma.
-/
