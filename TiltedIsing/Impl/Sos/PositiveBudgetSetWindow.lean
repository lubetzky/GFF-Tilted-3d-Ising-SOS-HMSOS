-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.FirstFiberProposition
public import TiltedIsing.Impl.Interface.ReplacementPatchFirstFiber

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

/-- Canonical finset for an arbitrary set of reference plaquettes. The vertices, direction
labelled edges, and arrow occurrences are finite on a finite-index quotient. -/
noncomputable def sosFirstFiberWindowFinset (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (W : Set (QuotientReferencePlaquette Q h)) :
    Finset (QuotientReferencePlaquette Q h) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (QuotientEdgeOrbit Q) := inferInstance
  letI : Fintype (QuotientReferenceArrowOccurrence Q h) := inferInstance
  letI : Finite (QuotientReferencePlaquette Q h) := by
    let f : QuotientReferencePlaquette Q h →
        TransverseQuotientSites Q ⊕ QuotientReferenceArrowOccurrence Q h := fun q =>
      match q with
      | .dot v => Sum.inl v
      | .arrow a => Sum.inr a
    have hf : Function.Injective f := by
      intro a b hab
      cases a <;> cases b <;> cases hab <;> rfl
    exact Finite.of_injective f hf
  exact W.toFinite.toFinset

/-- The canonical window finset preserves the cardinality of the source set. -/
theorem sosFirstFiberWindowFinset_card (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (W : Set (QuotientReferencePlaquette Q h)) :
    (sosFirstFiberWindowFinset Q h W).card = W.ncard := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (QuotientEdgeOrbit Q) := inferInstance
  letI : Fintype (QuotientReferenceArrowOccurrence Q h) := inferInstance
  letI : Finite (QuotientReferencePlaquette Q h) := by
    let f : QuotientReferencePlaquette Q h →
        TransverseQuotientSites Q ⊕ QuotientReferenceArrowOccurrence Q h := fun q =>
      match q with
      | .dot v => Sum.inl v
      | .arrow a => Sum.inr a
    have hf : Function.Injective f := by
      intro a b hab
      cases a <;> cases b <;> cases hab <;> rfl
    exact Finite.of_injective f hf
  rw [sosFirstFiberWindowFinset, Set.ncard_eq_toFinset_card W (Set.toFinite W)]

/-- The first-fiber window estimate applies to an arbitrary set of reference plaquettes on the
finite periodic carrier: convert it to its canonical finset and preserve its cardinality
(Proposition 3.19 [`prop:sos-positive-expansion`]; Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). This closes the finite-window
conversion needed when the source writes a set `W` while the first-fiber proposition is stated
for finite windows. -/
theorem sosFirstFiber_setWindowBudget :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ (t : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
      (φ : Cube → Bool) (H : HmsosTorusSurface n Θ₁ Θ₂ M),
      tetris 0 H.1 = φ → t₀ ≤ t →
      ∀ W : Set (QuotientReferencePlaquette (sosFirstFiberQuotient n Θ₁ Θ₂)
        (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H)),
        sosInnerReferenceBudgetSum t (sosFirstFiberQuotient n Θ₁ Θ₂)
          (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H)
          (sosFirstFiberWindowFinset (sosFirstFiberQuotient n Θ₁ Θ₂)
            (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) W) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.ncard : ℝ))) := by
  classical
  rcases sosFirstFiber_node with ⟨_, ⟨C, t₀, hC, hrest⟩⟩
  refine ⟨C, t₀, hC, ?_⟩
  intro t n Θ₁ Θ₂ M φ H hH ht W
  have hparts := hrest t n Θ₁ Θ₂ M φ H hH ht
  have hcard := sosFirstFiberWindowFinset_card
    (sosFirstFiberQuotient n Θ₁ Θ₂)
    (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) W
  have hfirst := hparts.1.1
    (sosFirstFiberWindowFinset (sosFirstFiberQuotient n Θ₁ Θ₂)
      (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) W)
  simpa only [hcard] using hfirst

/-- The finite physical replacement window has area `|W| + E₁` when every lower-history
component is carried by `W` (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). This is the SOS-window
adapter for the already compiled physical-orbit identity in `Interface.ReplacementPatch`. -/
theorem sosPositiveBudget_replacementWindow_area
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : W ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hW : ∀ C : (historyOverlapGraph h).ConnectedComponent,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyFootprint h C ⊆ W) :
    (interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1 W).Finite ∧
      ((interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1 W).ncard : ℝ) =
        W.ncard + h.excess := by
  exact Interface.interfaceHistoryReplacementPatch_finite_card h W hWφ hW

/-- Removed reference face orbits of the first (outer) step are covered by the corresponding
outer defect footprints (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). This is the outer-only
containment needed for the intermediate replacement window. -/
theorem sosPositiveBudget_outerRemovedOrbits_subset
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (houter : ∀ a : HistoryOuterDefect h,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyOuterFootprint h a ⊆ W) :
    interfaceQuotientFaces n Θ₁ Θ₂ φ.1 \
      interfaceQuotientFaces n Θ₁ Θ₂ h.intermediate ⊆ W := by
  rintro q ⟨⟨r, hrφ, rfl⟩, hnotH⟩
  have hrH : r ∉ orientedReferenceFaces h.intermediate := by
    intro hr
    exact hnotH ⟨r, hr, rfl⟩
  have hremoved : r ∈ orientedReferenceFaces φ.1 \
      orientedReferenceFaces
        (combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 h.outerDefects h.outerSeparated) := by
    rw [← h.intermediateIsPatch]
    exact ⟨hrφ, hrH⟩
  obtain ⟨a, ha, hface⟩ := combineAxisDefectFamily_removed_face
    h.outerDefects h.outerSeparated r hremoved
  apply houter ⟨a, ha⟩
  exact ⟨r, axisDefectRemovedFaces_subset a hface, rfl⟩

/-- The intermediate replacement window has area `|W| + E₁` under the source's outer-only
restriction. The removed faces are covered by outer footprints; no inner carried-footprint
condition is needed (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosPositiveBudget_intermediateReplacementWindow_area
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : W ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (houter : ∀ a : HistoryOuterDefect h,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyOuterFootprint h a ⊆ W) :
    (interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1 W).Finite ∧
      ((interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1 W).ncard : ℝ) =
        W.ncard +
          ((TiltedIsing.isingEnergy n h.intermediate : ℝ) -
            TiltedIsing.isingEnergy n φ.1) := by
  obtain ⟨Mφ, hMφ⟩ := φ.2
  obtain ⟨MH, hMH⟩ := h.intermediatePeriodic
  obtain ⟨hA, hAc⟩ := interfaceQuotientFaces_finite_area n Θ₁ Θ₂ Mφ φ.1 hMφ
  obtain ⟨hB, hBc⟩ := interfaceQuotientFaces_finite_area n Θ₁ Θ₂ MH h.intermediate hMH
  refine ⟨hB.subset (by
      intro q hq
      rcases hq with hq | hq
      · exact hq.2
      · exact hq.1), ?_⟩
  have hcard := replacementPatch_ncard_add
    (interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (interfaceQuotientFaces n Θ₁ Θ₂ h.intermediate) W hA hB hWφ
    (sosPositiveBudget_outerRemovedOrbits_subset h W houter)
  change (interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1 W).ncard +
      (interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard =
    W.ncard + (interfaceQuotientFaces n Θ₁ Θ₂ h.intermediate).ncard at hcard
  rw [hAc, hBc] at hcard
  have hcardR :
      ((interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1 W).ncard : ℝ) +
        TiltedIsing.isingEnergy n φ.1 =
      W.ncard + TiltedIsing.isingEnergy n h.intermediate := by
    exact_mod_cast hcard
  linarith

/-- For the source's actual carrier relation, restricting an inner carried footprint to `W` is
equivalent to restricting its faces to the replacement window. The outer-footprint condition is
used exactly on newly created intermediate faces; common faces retain their singleton carrier
(Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosPositiveBudget_innerWindow_iff_carriedWindow
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (houter : ∀ a : HistoryOuterDefect h,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyOuterFootprint h a ⊆ W)
    (γ : HistoryInnerDefect h) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyCarriedFootprint h γ ⊆ W ↔
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyInnerFootprint h γ ⊆
          interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1 W := by
  classical
  constructor
  · intro hcarried r hr
    rcases hr with ⟨q, hq, rfl⟩
    have hqH : q ∈ orientedReferenceFaces h.intermediate := hq.1
    by_cases hqφ : q ∈ orientedReferenceFaces φ.1
    · have hqCarrier : q ∈ historyCarriedFootprint h γ := by
        apply Set.mem_iUnion₂.mpr
        refine ⟨q, hq, ?_⟩
        rw [Interface.historyFaceCarrier_eq_singleton h q ⟨hqH, hqφ⟩]
        exact Set.mem_singleton q
      have hqW := hcarried ⟨q, hqCarrier, rfl⟩
      change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1 W
      exact Or.inl ⟨hqW, ⟨q, hqH, rfl⟩⟩
    · change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1 W
      refine Or.inr ⟨⟨q, hqH, rfl⟩, ?_⟩
      intro hqφOrbit
      obtain ⟨M, hφperiodic⟩ := φ.2
      have hqφRaw := (Interface.mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ M
        φ.1 hφperiodic q).mp hqφOrbit
      exact hqφ hqφRaw
  · intro hwindow r hr
    rcases hr with ⟨r, hrCarried, rfl⟩
    obtain ⟨q, hq, hqr⟩ := Set.mem_iUnion₂.mp hrCarried
    have hqH : q ∈ orientedReferenceFaces h.intermediate := hq.1
    have hrCarrier : r ∈ historyFaceCarrier h q := hqr
    by_cases hqφ : q ∈ orientedReferenceFaces φ.1
    · rw [Interface.historyFaceCarrier_eq_singleton h q ⟨hqH, hqφ⟩] at hrCarrier
      have hrq : r = q := Set.mem_singleton_iff.mp hrCarrier
      subst r
      have hqWindow : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
          interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1 W :=
        hwindow ⟨q, hq, rfl⟩
      change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈ W
      rcases hqWindow with ⟨hqW, _⟩ | ⟨_, hqnotφ⟩
      · exact hqW
      · obtain ⟨M, hφperiodic⟩ := φ.2
        have hqφOrbit := (Interface.mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ M
          φ.1 hφperiodic q).mpr hqφ
        exact False.elim (hqnotφ hqφOrbit)
    · have hqNew : q ∈ orientedReferenceFaces h.intermediate \
          orientedReferenceFaces φ.1 := ⟨hqH, hqφ⟩
      obtain ⟨a, ha, _⟩ := Interface.history_unique_creator h q hqNew
      rw [Interface.historyFaceCarrier_eq_outerFootprint h q hqNew a ha] at hrCarrier
      apply houter a
      exact ⟨r, hrCarrier, rfl⟩

end TiltedIsing.Impl.Sos

end

/-!
## Finite-set window form used by `st:sos-positive-budget`

```lean
theorem sosFirstFiber_setWindowBudget:
 ∃ C t₀ : ℝ, 0 < C ∧ ∀ (t: ℝ) (n Θ₁ Θ₂ : ℕ+) (M: ℕ)
 (φ : Cube → Bool) (H: HmsosTorusSurface n Θ₁ Θ₂ M),
 tetris 0 H.1 = φ → t₀ ≤ t →
 ∀ W: Set (QuotientReferencePlaquette (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H)),
 sosInnerReferenceBudgetSum t (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H)
 (sosFirstFiberWindowFinset (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) W) ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.ncard: ℝ)))
```

* Absolute constants `C,t₀`: the leading existential binders, inherited from
 `sosFirstFiber_node`.
* Periodic HMSOS reference `H` and `T₁ H = φ`: the displayed binders and equality premise.
* Arbitrary reference-plaquette set `W`: the final universal binder; finiteness follows from
 the finite quotient carrier, with no extra hypothesis. Its finite representation
 is `sosFirstFiberWindowFinset`.
* Restricted inner gas sum and its rate: the conclusion. The canonical finset conversion
 preserves cardinality by `sosFirstFiberWindowFinset_card`.

This is a helper for the inner layer of `st:sos-positive-budget`; it does not prove the
two-stage history bridge or the source budget node.

-/

/-!
## Intermediate replacement-window area under outer restriction

```lean
theorem sosPositiveBudget_intermediateReplacementWindow_area
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : W ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (houter : ∀ a : HistoryOuterDefect h,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyOuterFootprint h a ⊆ W) :
    (interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1 W).Finite ∧
      ((interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1 W).ncard : ℝ) =
        W.ncard +
          ((TiltedIsing.isingEnergy n h.intermediate : ℝ) -
            TiltedIsing.isingEnergy n φ.1)
```

* The fixed periodic monotone reference and actual lower history are `φ`, `hφ`, and `h`.
* `W` is a set of oriented physical face orbits; `hWφ` restricts it to reference faces.
* `houter` places each outer defect footprint in `W`, exactly the first restriction at
  Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]. No inner carried-footprint premise is used.
* The replacement patch is on the intermediate surface `h.intermediate`; its area is
  `|W| + E₁`, with the frozen energy difference in the conclusion giving the first-stage excess.

-/

/-!
## Replacement-window area identity for `st:sos-positive-budget`

```lean
theorem sosPositiveBudget_replacementWindow_area
 {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
 {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (W: Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
 (hWφ : W ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
 (hW: ∀ C: (historyOverlapGraph h).ConnectedComponent,
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 historyFootprint h C ⊆ W):
 (interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1 W).Finite ∧
 ((interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1 W).ncard: ℝ) =
 W.ncard + h.excess
```

* Periodic monotone reference and two-step history: `φ`, `hφ`, and `h`.
* Reference window: `W`, restricted to the reference surface by `hWφ`.
* Outer footprint restriction: each connected-component footprint is in `W` by `hW`; in
 particular each outer footprint and each removed face is in `W`.
* Replacement window and exact area identity: the conclusion, matching
 Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`].
* Carrier note: this is the physical oriented-face quotient form of the replacement-area
 identity. The correspondence from this carrier to the outer reference-plaquette window
 needed for the full node is not part of this helper.

-/

/-!
## Inner-window/carried-window equivalence for `st:sos-positive-budget`

```lean
theorem sosPositiveBudget_innerWindow_iff_carriedWindow
 {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
 {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (W: Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
 (houter: ∀ a: HistoryOuterDefect h,
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 historyOuterFootprint h a ⊆ W)
 (γ : HistoryInnerDefect h):
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 historyCarriedFootprint h γ ⊆ W ↔
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 historyInnerFootprint h γ ⊆
 interfaceReplacementPatch n Θ₁ Θ₂ h.intermediate φ.1 W
```

* Fixed reference and two-step history: `φ`, `hφ`, and `h`.
* Reference window: `W` on the physical oriented-face quotient.
* Outer defects restricted to `W`: `houter`.
* Inner defect: `γ`.
* Equivalence of the carried restriction and replacement-window restriction: the biconditional
 conclusion, matching Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]; common faces use singleton
 carriers, and added faces use their unique outer creator's footprint.
* Carrier note: this proves the source carrier step on the common physical quotient. The map
 from the resulting replacement window to the inner reference-plaquette carrier is still
 needed to apply Lemma 3.15 [`lem:sos-inner-gas`] to the actual two-step history.

-/
