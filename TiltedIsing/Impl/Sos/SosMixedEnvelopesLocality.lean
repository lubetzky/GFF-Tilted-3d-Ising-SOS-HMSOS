-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMixedEnvelopes
public import TiltedIsing.Impl.Sos.PositiveBudgetNode
public import TiltedIsing.Impl.Sos.OuterReferenceFaceCorrespondence

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

local instance sosMixedLocalityTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The periodic lozenge associated to one reference plaquette in the outer carrier. The
carrier equivalence retains the oriented physical face, and the stack-cover projection then
forgets only its representative lift (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
noncomputable def sosMixedEnvelopesBudgetTile
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1)
    (q : QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ))) : PeriodicTile n Θ₁ Θ₂ :=
  sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)
    (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ) q)

/-- The source-window representative of a finite periodic tile pattern. -/
noncomputable def sosMixedEnvelopesBudgetWindow
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ))) :=
  {q | sosMixedEnvelopesBudgetTile hφ q ∈ P}

/-- Every tile in a carried component is represented by each of its assigned face labels. -/
theorem sosMixedEnvelopes_componentFace_tile_mem
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (q : OrientedReferenceFace) (hq : q ∈ Interface.historyFootprint h C) :
    sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)
      ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
        ⟨q, Interface.historyFootprint_subset h C hq, rfl⟩⟩ ∈
      sosStackCoverComponentPeriodicTiles h C := by
  classical
  let t : SosStackCoverTile n Θ₁ Θ₂ φ :=
    ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
      ⟨q, Interface.historyFootprint_subset h C hq, rfl⟩⟩
  have ht : t ∈ sosStackCoverComponentFaceTiles h C := by
    unfold sosStackCoverComponentFaceTiles
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · exact ⟨q, hq, rfl⟩
  exact Finset.mem_image.mpr ⟨t, ht, rfl⟩

/-- A face in an actual component footprint belongs to the source window whenever that
component's periodic tile footprint is contained in `P`. -/
theorem sosMixedEnvelopes_componentFace_inBudgetWindow
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hC : sosStackCoverComponentPeriodicTiles h C ⊆ P)
    (q : OrientedReferenceFace) (hq : q ∈ Interface.historyFootprint h C) :
    (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ)).symm
        ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
          ⟨q, Interface.historyFootprint_subset h C hq, rfl⟩⟩ ∈
      sosMixedEnvelopesBudgetWindow hφ P := by
  change sosMixedEnvelopesBudgetTile hφ
    ((sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ)).symm
        ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
          ⟨q, Interface.historyFootprint_subset h C hq, rfl⟩⟩) ∈ P
  unfold sosMixedEnvelopesBudgetTile
  have htile := sosMixedEnvelopes_componentFace_tile_mem h C q hq
  rw [(sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)).apply_symm_apply]
  exact hC htile

/-- Every base component footprint is contained in its selected enlarged pattern: the high
branch keeps the base footprint, and the low branch's deterministic witness contains it
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedComponentPattern_containsBase
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentPeriodicTiles h C ⊆ sosEnlargedComponentPattern S h C := by
  classical
  by_cases hhigh : ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) /
      Real.sqrt β ≤ sosComponentTotalExcess h C
  · simp [sosEnlargedComponentPattern, hhigh]
  · simpa [sosEnlargedComponentPattern, hhigh] using
      (sosEnlargedComponentPattern_isWitness_of_lowExcess S h C
        (lt_of_not_ge hhigh)).contains

/-- In the low-excess branch, the selected enlarged pattern is the canonical periodic stack
enlargement, not an arbitrary witness. This exposes the geometric construction used when
transporting enlarged patterns between references (§3.2.5 [`sec:sos-mixed-coefficients`]; Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosEnlargedComponentPattern_eq_periodicStackEnlargement_of_lowExcess
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (hlow : sosComponentTotalExcess h C <
      ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β) :
    (sosEnlargedComponentPattern S h C : Set (PeriodicTile n Θ₁ Θ₂)) =
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.1)
        (sosStackCoverComponentPeriodicTiles h C)
        (sosStackCoverComponentPeriodicPieces h C)
        (historyLength β) (historyRadius β) := by
  exact (sosEnlargedComponentPattern_isWitness_of_lowExcess S h C hlow).construction

/-! ## `sosEnlargedComponentPattern_eq_periodicStackEnlargement_of_lowExcess`

Lean statement, verbatim:

```lean
theorem sosEnlargedComponentPattern_eq_periodicStackEnlargement_of_lowExcess
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (hlow : sosComponentTotalExcess h C <
      ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β) :
    (sosEnlargedComponentPattern S h C : Set (PeriodicTile n Θ₁ Θ₂)) =
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.1)
        (sosStackCoverComponentPeriodicTiles h C)
        (sosStackCoverComponentPeriodicPieces h C)
        (historyLength β) (historyRadius β)
```

* The scale and low-excess hypotheses select the source's low branch (`S`, `β`, `h`, `C`,
  `hlow`; §3.2.5 [`sec:sos-mixed-coefficients`]).
* The history and component provide the stack-cover tiles and pieces (`h`, `C`; Proposition 3.21 [`prop:sos-witness`]).
* The conclusion identifies the chosen finite pattern with the canonical periodic stack
  enlargement over the reference tiling and history scales, by the witness `construction` field.
* This helper removes witness-choice ambiguity within one reference. It does not prove the
  cross-reference locality of the full enlarged coefficient.

-/

/-! ## `sosEnlargedComponentPattern_containsBase`

Lean statement, verbatim:

```lean
theorem sosEnlargedComponentPattern_containsBase
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentPeriodicTiles h C ⊆ sosEnlargedComponentPattern S h C
```

* The reference, history, and one of its carried components are `φ`, `h`, and `C`.
* The two branches of `sosEnlargedComponentPattern` use the source alternatives at
  §3.2.5 [`sec:sos-mixed-coefficients`]: the high-excess branch equals the base stack footprint; the low-excess branch is
  a periodic witness whose `contains` field includes that footprint.
* The conclusion is the base-footprint inclusion needed to localize a history counted by the
  enlarged coefficient.
* This is a helper, not `prop:sos-mixed-envelopes#locality-and-bound`.

-/

/-- If a history is included in the enlarged coefficient of `P`, each one of its base component
footprints lies in `P`; this follows from the union test after applying
`sosEnlargedComponentPattern_containsBase` (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedSummand_baseFootprints_subset
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hIncluded : sosEnlargedSummandIncluded S h P) :
    ∀ C : (Interface.historyOverlapGraph h).ConnectedComponent,
      sosStackCoverComponentPeriodicTiles h C ⊆ P := by
  classical
  rcases hIncluded with ⟨_, hUnion⟩
  intro C t ht
  have htQ : t ∈ sosEnlargedComponentPattern S h C :=
    sosEnlargedComponentPattern_containsBase S h C ht
  have htUnion : t ∈ sosEnlargedHistoryUnion S h :=
    Set.mem_iUnion.mpr ⟨C, htQ⟩
  rw [hUnion] at htUnion
  exact htUnion

/-! ## `sosEnlargedSummand_baseFootprints_subset`

Lean statement, verbatim:

```lean
theorem sosEnlargedSummand_baseFootprints_subset
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hIncluded : sosEnlargedSummandIncluded S h P) :
    ∀ C : (Interface.historyOverlapGraph h).ConnectedComponent,
      sosStackCoverComponentPeriodicTiles h C ⊆ P
```

* The history summand is selected by `hIncluded`; its enlarged graph is nonempty-connected and
  its enlarged union is exactly `P` (§3.2.5 [`sec:sos-mixed-coefficients`]).
* For each base component, its original stack-cover footprint is included in its selected
  pattern by `sosEnlargedComponentPattern_containsBase`.
* The union equality then places every base footprint inside `P`, as used in the locality step
  of the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`].
* This helper does not identify histories over two different references.

-/

/-- The base-footprint containment of an enlarged summand makes it one of the histories
enumerated by the positive collection budget on the corresponding quotient window
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedSummand_restrictedByTiles
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hIncluded : sosEnlargedSummandIncluded S h P) :
    sosRestrictedHistoryAllowed φ hφ (sosMixedEnvelopesBudgetWindow hφ P) h := by
  classical
  have hbase := sosEnlargedSummand_baseFootprints_subset S h P hIncluded
  constructor
  · intro a
    have hcomponent := Interface.historyAssignedFootprint_subset_component h
      (Sum.inl a)
    intro w hw
    rcases hw with ⟨v, hv, rfl⟩
    rcases hv with ⟨q, hq, hvEq⟩
    have hqRef : q ∈ orientedReferenceFaces
        (sosOuterSurfaceReference φ hφ).1 := by
      simpa [sosOuterSurfaceReference] using hq.1
    have hv' : v = ⟨Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
        ⟨q, hqRef, rfl⟩⟩ := Subtype.ext hvEq
    have hq' : q ∈ Interface.historyOuterFootprint h a := by
      simpa [Interface.historyOuterFootprint, sosBudgetOuterFootprint] using hq
    have hqC := hcomponent hq'
    have hqWindow := sosMixedEnvelopes_componentFace_inBudgetWindow h
      ((Interface.historyOverlapGraph h).connectedComponentMk (Sum.inl a)) P
      (hbase ((Interface.historyOverlapGraph h).connectedComponentMk (Sum.inl a))) q hqC
    rw [hv']
    exact hqWindow
  · intro g
    intro q hq
    rcases hq with ⟨r, hr, rfl⟩
    have hcomponent := Interface.historyAssignedFootprint_subset_component h
      (Sum.inr g)
    have hrC := hcomponent hr
    have hrWindow := sosMixedEnvelopes_componentFace_inBudgetWindow h
      ((Interface.historyOverlapGraph h).connectedComponentMk (Sum.inr g)) P
      (hbase ((Interface.historyOverlapGraph h).connectedComponentMk (Sum.inr g))) r hrC
    let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ)
    let u := e.symm ⟨Interface.quotientOrientedFace
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r,
        ⟨r, Interface.historyFootprint_subset h _ hrC, rfl⟩⟩
    have hu : u ∈ sosMixedEnvelopesBudgetWindow hφ P := hrWindow
    change Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r ∈
      sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ)
      (sosMixedEnvelopesBudgetWindow hφ P)
    refine ⟨u, hu, ?_⟩
    dsimp [u, e, sosOuterPhysicalWindow]
    exact congrArg Subtype.val (e.apply_symm_apply
      ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r,
        ⟨r, Interface.historyFootprint_subset h _ hrC, rfl⟩⟩)

/-! ## `sosEnlargedSummand_restrictedByTiles`

Lean statement, verbatim:

```lean
theorem sosEnlargedSummand_restrictedByTiles
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (S: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (P: Finset (PeriodicTile n Θ₁ Θ₂))
 (hIncluded: sosEnlargedSummandIncluded S h P):
 sosRestrictedHistoryAllowed φ hφ (sosMixedEnvelopesBudgetWindow hφ P) h
```

* The fixed torus, scale record, history, and pattern are `φ`, `S`, `h`, and `P`
 (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]).
* The selected history is the source summand selected by its enlarged graph and union tests
 (`hIncluded`; §3.2.5 [`sec:sos-mixed-coefficients`]).
* The component base-footprint inclusion follows from `sosEnlargedSummand_baseFootprints_subset`.
* Each outer and carried-inner footprint maps into the window whose tiles are in `P`; the
 window is the preimage under the source face-to-tile correspondence, retaining period offsets
 (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]).

-/

/-- The quotient window contains no more plaquettes than the prescribed tile pattern, since
the source face-to-tile correspondence is injective (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedEnvelopesBudgetWindow_ncard_le
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (sosMixedEnvelopesBudgetWindow hφ P).ncard ≤ P.card := by
  classical
  let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  let f := sosMixedEnvelopesBudgetTile hφ
  let W := sosMixedEnvelopesBudgetWindow hφ P
  have hf : Function.Injective f := by
    intro q r hqr
    apply e.injective
    apply sosStackCoverTileToPeriodicTile_injective (φ := φ) (hφ := hφ)
    simpa [f, sosMixedEnvelopesBudgetTile, e] using hqr
  have hcard := Set.ncard_le_ncard_of_injOn (s := W) f
    (by
      intro q hq
      exact hq)
    (by
      intro q hq r hr heq
      exact hf heq)
    (Finset.finite_toSet P)
  simpa [W, Set.ncard_coe_finset] using hcard

/-! ## `sosMixedEnvelopesBudgetWindow_ncard_le`

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopesBudgetWindow_ncard_le
 {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
 (hφ : IsMonotoneSurface φ.1) (P: Finset (PeriodicTile n Θ₁ Θ₂)):
 (sosMixedEnvelopesBudgetWindow hφ P).ncard ≤ P.card
```

* The fixed reference and prescribed pattern are `φ` and `P` (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]).
* The conclusion bounds the plaquette window cardinality by the tile count of `P`; it uses
 injectivity of the reference-face orbit to periodic-tile map and so retains inherited periods.

-/

/-- An enlarged coefficient summand is among the histories charged by the positive collection
budget on its source window (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedCoefficients_le_restrictedHistorySum
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
      ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if sosRestrictedHistoryAllowed φ hφ (sosMixedEnvelopesBudgetWindow hφ P) h then
          ENNReal.ofReal (Real.exp (-β * h.excess)) else 0 := by
  classical
  unfold sosEnlargedCoefficients
  apply ENNReal.tsum_le_tsum
  intro h
  by_cases hincluded : sosEnlargedSummandIncluded S h P
  · have hincluded' :
        SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
          sosEnlargedHistoryUnion S h = (P : Set (PeriodicTile n Θ₁ Θ₂)) := hincluded
    have hallowed := sosEnlargedSummand_restrictedByTiles S h P hincluded
    simp [hincluded', hallowed]
  · have hincluded' :
        ¬ (SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
          sosEnlargedHistoryUnion S h = (P : Set (PeriodicTile n Θ₁ Θ₂))) := hincluded
    simp [hincluded']

/-! ## `sosEnlargedCoefficients_le_restrictedHistorySum`

Lean statement, verbatim:

```lean
theorem sosEnlargedCoefficients_le_restrictedHistorySum
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (S: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (P: Finset (PeriodicTile n Θ₁ Θ₂)):
 sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
 ∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ,
 if sosRestrictedHistoryAllowed φ hφ (sosMixedEnvelopesBudgetWindow hφ P) h then
 ENNReal.ofReal (Real.exp (-β * h.excess)) else 0
```

* The scales, torus reference, and pattern are `S`, `φ`, and `P` (§3.2.5 [`sec:sos-mixed-coefficients`]).
* Every enlarged summand has all its component footprints in `P`, and hence passes the source
 positive-budget restriction on the pulled-back window (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]).
* The conclusion is termwise domination by the actual restricted two-step history series.

-/

private theorem sosEnlargedFatCoefficient_le_coefficient_aux
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
      sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P := by
  classical
  unfold sosEnlargedFatCoefficient sosEnlargedCoefficients
  apply ENNReal.tsum_le_tsum
  intro h
  by_cases hincluded :
      SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
        sosEnlargedHistoryUnion S h = (P : Set (PeriodicTile n Θ₁ Θ₂))
  · by_cases hthin : sosEnlargedSummandIsThin β h P
    · have hthin' : historyThinThreshold β * (P.card : ℝ) ≤
          sosEnlargedHighExcessFootprintSize β h := by
        simpa [sosEnlargedSummandIsThin] using hthin
      simp [sosEnlargedSummandIncluded, sosEnlargedSummandIsThin,
        sosEnlargedCoefficientWeight, hincluded, hthin']
    · have hthin' : ¬ (historyThinThreshold β * (P.card : ℝ) ≤
          sosEnlargedHighExcessFootprintSize β h) := by
        simpa [sosEnlargedSummandIsThin] using hthin
      simp [sosEnlargedSummandIncluded, sosEnlargedSummandIsThin,
        sosEnlargedCoefficientWeight, hincluded, hthin']
  · simp [sosEnlargedSummandIncluded, hincluded]

/-- The total and fat enlarged coefficients satisfy the exponential part of
`prop:sos-mixed-envelopes#locality-and-bound`, using the positive collection budget
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedCoefficients_and_fat_le_positiveBudget :
    ∃ C β₀ : ℝ, 0 < C ∧
      ∀ (β : ℝ), β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
          (P : Finset (PeriodicTile n Θ₁ Θ₂)),
          sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) ∧
          sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) := by
  classical
  obtain ⟨C, β₀, ε, hC, hbudget⟩ := sosPositiveBudget_node
  refine ⟨C, β₀, hC, ?_⟩
  intro β hβ n Θ₁ Θ₂ S φ hφ P
  rcases hbudget β hβ with ⟨hε, hεshift, hrate, hsum⟩
  let W := sosMixedEnvelopesBudgetWindow hφ P
  have hwindowCard := sosMixedEnvelopesBudgetWindow_ncard_le hφ P
  have hwindowBudget := hsum n Θ₁ Θ₂ φ hφ W
  have htotal := sosEnlargedCoefficients_le_restrictedHistorySum
    (φ := φ) (hφ := hφ) S P
  have hexponent :
      (ε β + ε (β - ε β)) * (W.ncard : ℝ) ≤
        (C * Real.exp (-β / 64)) * (P.card : ℝ) := by
    have hrate0 : 0 ≤ ε β + ε (β - ε β) := add_nonneg hε hεshift
    calc
      _ ≤ (ε β + ε (β - ε β)) * (P.card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hwindowCard) hrate0
      _ ≤ (C * Real.exp (-β / 64)) * (P.card : ℝ) :=
        mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)
  have htotal' :
      sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) :=
    htotal.trans (hwindowBudget.trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr hexponent)))
  constructor
  · exact htotal'
  · exact (sosEnlargedFatCoefficient_le_coefficient_aux S P).trans htotal'

/-! ## `sosEnlargedCoefficients_and_fat_le_positiveBudget`

Lean statement, verbatim:

```lean
theorem sosEnlargedCoefficients_and_fat_le_positiveBudget :
    ∃ C β₀ : ℝ, 0 < C ∧
      ∀ (β : ℝ), β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
          (P : Finset (PeriodicTile n Θ₁ Θ₂)),
          sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) ∧
          sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ)))
```

* The sufficiently large inverse-temperature threshold and absolute rate constant are `β₀`
  and `C` (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]; the source leaves the constant unquantified).
* The period, scale regime, reference surface, and finite pattern are `n`, `Θ₁`, `Θ₂`, `S`,
  `φ`, and `P`.
* The first conclusion is the positive collection budget bound for the total enlarged
  coefficient; the second follows from the termwise fat-subseries bound.
* The window is the inverse image of `P` under the face-to-tile map; its cardinality is at most
  `|P|`. The proof uses `sosPositiveBudget_node` at `t = β` and does not add a source premise.

-/

/-- The fat coefficient is a subseries of the full enlarged coefficient
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedFatCoefficient_le_coefficient
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
      sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P := by
  classical
  unfold sosEnlargedFatCoefficient sosEnlargedCoefficients
  apply ENNReal.tsum_le_tsum
  intro h
  by_cases hIncluded :
      SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
        sosEnlargedHistoryUnion S h = (P : Set (PeriodicTile n Θ₁ Θ₂))
  · by_cases hThin : sosEnlargedSummandIsThin β h P
    · have hThin' : historyThinThreshold β * (P.card : ℝ) ≤
          sosEnlargedHighExcessFootprintSize β h := by
        simpa [sosEnlargedSummandIsThin] using hThin
      simp [sosEnlargedSummandIncluded, sosEnlargedSummandIsThin,
        sosEnlargedCoefficientWeight, hIncluded, hThin']
    · have hThin' : ¬ historyThinThreshold β * (P.card : ℝ) ≤
          sosEnlargedHighExcessFootprintSize β h := by
        simpa [sosEnlargedSummandIsThin] using hThin
      simp [sosEnlargedSummandIncluded, sosEnlargedSummandIsThin,
        sosEnlargedCoefficientWeight, hIncluded, hThin']
  · simp [sosEnlargedSummandIncluded, sosEnlargedSummandIsThin,
      hIncluded]

/-! ## `sosEnlargedFatCoefficient_le_coefficient`

Lean statement, verbatim:

```lean
theorem sosEnlargedFatCoefficient_le_coefficient
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
      sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P
```

* The source's fat sum is restricted to included histories that fail the thin classification
  (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]).
* The full coefficient includes every included history (§3.2.5 [`sec:sos-mixed-coefficients`]).
* Termwise inclusion proves the subseries inequality; this is only the comparison clause, not
  the exponential coefficient bound.

-/

end

end TiltedIsing.Impl.Sos

end
