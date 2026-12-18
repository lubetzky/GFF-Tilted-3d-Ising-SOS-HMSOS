-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicCommonSlices

/-! # Exact decoded changes under planar reference copying

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Reference copying preserves actual finite spin
changes in both stages, rather than only support projections or energies.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}
variable (h : SosFinitePlanarHistory φ) (ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace) (hP : ∀ d, h.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)

/-- The actual changed intermediate cubes are unchanged by copying. -/
theorem rebase_intermediate_changes :
    {c | (h.rebase ψ P hP hψP).intermediate.1 c ≠ ψ.spin c} =
      {c | h.intermediate.1 c ≠ φ.spin c} := by
  apply planarHistory_rebaseSpin_changes
  intro c hc
  exact h.intermediate_reference_eq ψ P hP hψP c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))

include hP hψP in
/-- Original references agree on every actually supported final-stage fiber,
by the common carried pattern and the complete inner patch equation. -/
theorem final_originalReference_eq (c : Cube)
    (hc : axisPlanePoint 1 c ∈ axisDefectSupport 1 h.finalState.1 h.intermediate.1) :
    φ.spin c = ψ.spin c := by
  obtain ⟨d, hd, hcd⟩ := (planarHistory_patch_support_iff 1 h.intermediate.1 h.finalState.1
    h.innerDefects h.innerPatch _).mp hc
  exact h.inner_originalReference_eq ψ P hP hψP ⟨d, hd⟩ c
    (mem_nbhd2_of_sqStarDist_le hcd (by simp [sqStarDist_eq_supDist]))

/-- The actual final changed cubes, measured relative to the original
reference of the whole two-step history, are unchanged by copying. -/
theorem rebase_final_changes :
    {c | (h.rebase ψ P hP hψP).finalState.1 c ≠ ψ.spin c} =
      {c | h.finalState.1 c ≠ φ.spin c} := by
  ext c
  change h.rebaseFinal ψ c ≠ ψ.spin c ↔ h.finalState.1 c ≠ φ.spin c
  change (if axisPlanePoint 1 c ∈ axisDefectSupport 1 h.finalState.1 h.intermediate.1 then
    h.finalState.1 c else h.rebaseIntermediate ψ c) ≠ ψ.spin c ↔ _
  by_cases hc : axisPlanePoint 1 c ∈ axisDefectSupport 1 h.finalState.1 h.intermediate.1
  · rw [if_pos hc, h.final_originalReference_eq ψ P hP hψP c hc]
  · rw [if_neg hc, planarHistory_eq_off_support 1 h.finalState.1 h.intermediate.1 c hc]
    exact Set.ext_iff.mp (h.rebase_intermediate_changes ψ P hP hψP) c

/-- Each actual outer candidate keeps precisely its decoded changed cubes. -/
theorem rebaseOuterEquiv_changes (a : h.OuterDefect) :
    {c | (h.rebaseOuterEquiv ψ P hP hψP a).1.1.1 c ≠ ψ.spin c} =
      {c | a.1.1.1 c ≠ φ.spin c} := by
  apply planarHistory_rebaseSpin_changes
  intro c hc
  exact planarHistory_referenceEq_of_commonFootprint 0 φ.spin ψ.spin
    (planarHistory_reference_orders φ).1 (planarHistory_reference_orders ψ).1
    (φ.ends 0) (ψ.ends 0) _ ((hP (.inl a)).trans hψP) c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))

/-- Each actual inner candidate keeps precisely its decoded changed cubes,
measured at its own actual intermediate reference. -/
theorem rebaseInnerEquiv_changes (g : h.InnerDefect) :
    {c | (h.rebaseInnerEquiv ψ P hP hψP g).1.1.1 c ≠ (h.rebase ψ P hP hψP).intermediate.1 c} =
      {c | g.1.1.1 c ≠ h.intermediate.1 c} := by
  apply planarHistory_rebaseSpin_changes
  intro c hc
  exact h.rebaseIntermediate_inner_eq ψ P hP hψP g c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))

/-- Membership in the canonical modification window is an actual changed
cube of one of its stored fields, not an extra enumeration witness. -/
theorem mem_modificationWindow_iff (c : Cube) :
    c ∈ h.modificationWindow ↔ h.intermediate.1 c ≠ φ.spin c ∨
      h.finalState.1 c ≠ φ.spin c ∨
      (∃ a : h.OuterDefect, a.1.1.1 c ≠ φ.spin c) ∨
      ∃ g : h.InnerDefect, g.1.1.1 c ≠ h.intermediate.1 c := by
  simp only [modificationWindow, Finset.mem_union, Finset.mem_biUnion, changes,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro (((hc | hc) | ⟨d, hd, hc⟩) | ⟨d, hd, hc⟩)
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨d, hd⟩, hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨d, hd⟩, hc⟩))
  · rintro (hc | hc | ⟨a, hc⟩ | ⟨g, hc⟩)
    · exact Or.inl (Or.inl (Or.inl hc))
    · exact Or.inl (Or.inl (Or.inr hc))
    · exact Or.inl (Or.inr ⟨a.1, a.2, hc⟩)
    · exact Or.inr ⟨g.1, g.2, hc⟩

/-- The same canonical modification window works in both references;
reference realizations introduce neither lost nor extra changed cubes. -/
theorem rebase_modificationWindow : (h.rebase ψ P hP hψP).modificationWindow = h.modificationWindow := by
  have hO (c : Cube) :
      (∃ a : (h.rebase ψ P hP hψP).OuterDefect, a.1.1.1 c ≠ ψ.spin c) ↔
      ∃ a : h.OuterDefect, a.1.1.1 c ≠ φ.spin c := by
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, rfl⟩ := (h.rebaseOuterEquiv ψ P hP hψP).surjective a
      exact ⟨b, (Set.ext_iff.mp (h.rebaseOuterEquiv_changes ψ P hP hψP b) c).mp ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨h.rebaseOuterEquiv ψ P hP hψP a,
        (Set.ext_iff.mp (h.rebaseOuterEquiv_changes ψ P hP hψP a) c).mpr ha⟩
  have hI (c : Cube) :
      (∃ g : (h.rebase ψ P hP hψP).InnerDefect,
        g.1.1.1 c ≠ (h.rebase ψ P hP hψP).intermediate.1 c) ↔
      ∃ g : h.InnerDefect, g.1.1.1 c ≠ h.intermediate.1 c := by
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨a, rfl⟩ := (h.rebaseInnerEquiv ψ P hP hψP).surjective g
      exact ⟨a, (Set.ext_iff.mp (h.rebaseInnerEquiv_changes ψ P hP hψP a) c).mp hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨h.rebaseInnerEquiv ψ P hP hψP g,
        (Set.ext_iff.mp (h.rebaseInnerEquiv_changes ψ P hP hψP g) c).mpr hg⟩
  ext c
  have hHc : (h.rebase ψ P hP hψP).intermediate.1 c ≠ ψ.spin c ↔
      h.intermediate.1 c ≠ φ.spin c := Set.ext_iff.mp (h.rebase_intermediate_changes ψ P hP hψP) c
  have hFc : (h.rebase ψ P hP hψP).finalState.1 c ≠ ψ.spin c ↔
      h.finalState.1 c ≠ φ.spin c := Set.ext_iff.mp (h.rebase_final_changes ψ P hP hψP) c
  rw [mem_modificationWindow_iff, mem_modificationWindow_iff, hO, hI, hHc, hFc]

end SosFinitePlanarHistory

end
end TiltedIsing.Impl.Sos
end

/-!
## Complete orbit and decoded-change transport

Statements are verbatim in the module's namespace and section variables.

* Period data: `n Θ₁ Θ₂` use the actual physical period lattice and each
 sorting direction's own projected period quotient, including offsets.
* Actual periodic states: `f` and `g` are fields on the physical quotient;
 `σ` is a full selected-sheet lifted state, unchanged off `S`.
* Embedded support data: `D`, `U`, `V` and `hSV`, `hDV`, `hU`, `hnear`,
 `hball`, `hV` explicitly require the supported sheet, both endpoints of
 every wall, and a fixed surrounding neighborhood to embed. These are
 construction-helper premises, not extra hypotheses of a source node.
* Slice labels: `i` is the actual sorting axis, `j` the face normal,
 `v`, `hv` the embedded slot. Both normal and occupied-side labels are
 retained in the physical face orbit and in the conclusion.
* Full image conclusions compare the complete periodic footprint/slice
 orbit images with the complete planar images. They do not restrict the
 periodic face set to a bounded height sample or only to the chosen sheet.
* Common-reference conclusions intersect with the actual original
 periodic reference. Its face test is proved orbit-invariant, preserving
 the complete common inner interval rather than a chosen representative.
* Planar reference hypotheses: `φ`, `ψ`, `P`, `hP`, `hψP` are actual
 references and the prescribed carried physical pattern. Local reference
 agreement is derived from that pattern by the preceding construction.
* Decoding conclusions preserve the exact changed cubes of each full
 configuration and each isolated stage candidate, and the canonical
 modification window itself, with the actual intermediate inner reference.
* The common-window existence quantifier precedes every compatible
 reference and every contributing history. Compatibility is an equal
 physical lift of the finite pattern, with `hR` in the source radius regime.
* These helpers do not assert the uniform coordinate-diameter estimate
 or identify complete actual component/enlargement tests with periodic
 coefficients. Those source obligations still require their instantiations.

### `rebase_intermediate_changes`

```lean
theorem rebase_intermediate_changes:
 {c | (h.rebase ψ P hP hψP).intermediate.1 c ≠ ψ.spin c} =
 {c | h.intermediate.1 c ≠ φ.spin c}
```

### `final_originalReference_eq`

```lean
theorem final_originalReference_eq (c: Cube)
 (hc: axisPlanePoint 1 c ∈ axisDefectSupport 1 h.finalState.1 h.intermediate.1):
 φ.spin c = ψ.spin c
```

### `rebase_final_changes`

```lean
theorem rebase_final_changes:
 {c | (h.rebase ψ P hP hψP).finalState.1 c ≠ ψ.spin c} =
 {c | h.finalState.1 c ≠ φ.spin c}
```

### `rebaseOuterEquiv_changes`

```lean
theorem rebaseOuterEquiv_changes (a: h.OuterDefect):
 {c | (h.rebaseOuterEquiv ψ P hP hψP a).1.1.1 c ≠ ψ.spin c} =
 {c | a.1.1.1 c ≠ φ.spin c}
```

### `rebaseInnerEquiv_changes`

```lean
theorem rebaseInnerEquiv_changes (g: h.InnerDefect):
 {c | (h.rebaseInnerEquiv ψ P hP hψP g).1.1.1 c ≠ (h.rebase ψ P hP hψP).intermediate.1 c} =
 {c | g.1.1.1 c ≠ h.intermediate.1 c}
```

### `mem_modificationWindow_iff`

```lean
theorem mem_modificationWindow_iff (c: Cube):
 c ∈ h.modificationWindow ↔ h.intermediate.1 c ≠ φ.spin c ∨
 h.finalState.1 c ≠ φ.spin c ∨
 (∃ a: h.OuterDefect, a.1.1.1 c ≠ φ.spin c) ∨
 ∃ g: h.InnerDefect, g.1.1.1 c ≠ h.intermediate.1 c
```

### `rebase_modificationWindow`

```lean
theorem rebase_modificationWindow: (h.rebase ψ P hP hψP).modificationWindow = h.modificationWindow
```

-/
