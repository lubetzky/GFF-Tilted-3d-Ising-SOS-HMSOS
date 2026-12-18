-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncodingCollections
public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletion
public import TiltedIsing.Impl.Interface.InterfaceComponentsInsertion
public import TiltedIsing.Impl.Interface.InterfaceFootprintsConnected

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Independent three-step interface history components

The parent lemma from the proof of Lemma 3.24 [`lem:interface-components`], packages connected assigned
footprints and disjoint supports, independent deletion and insertion, and the component-local
encoding. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-! The statement types below name the four source clauses of the parent lemma. -/

/-- The connected assigned-footprint and disjoint-support assertions in the proof of Lemma 3.24 [`lem:interface-components`]. -/
def InterfaceComponentsConnectedStatement
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : Prop :=
  (∀ d : InterfaceBaseObject X.lower X.verticalDefects,
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          interfaceBaseAssignedFootprint X.lower X.verticalDefects d)).Connected) ∧
    (∀ C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1)).Connected) ∧
    (∀ C D : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent, C ≠ D →
      Disjoint (projectedFootprintTriangleSupport
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1)
        (projectedFootprintTriangleSupport
          (interfaceBaseFootprintComponents X.lower X.verticalDefects D).1))

/-- The independent-deletion assertion in the proof of Lemma 3.24 [`lem:interface-components`]. -/
def InterfaceComponentsDeletionStatement
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) : Prop :=
  ∃ Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      Y.lower.outerDefects = interfaceRetainedOuterDefects X.lower X.verticalDefects keep ∧
      Y.lower.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects keep ∧
      Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep ∧
      HEq Y.verticalDefects (interfaceComponents_rebasedRetainedVerticalFamily X keep) ∧
      Y.interface = interfaceRestrictedInterface X keep ∧
      twoStepHistory.excess Y.lower =
        (∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n a.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1)) +
        ∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.intermediate) ∧
      Y.excess =
        (∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n a.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1)) +
        (∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.intermediate)) +
        ∑ d ∈ interfaceRetainedVerticalDefects X keep,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.finalSurface)

/-- The independent-insertion assertion in the proof of Lemma 3.24 [`lem:interface-components`]. -/
def InterfaceProposedGroupsInsertionStatement
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) : Prop :=
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  let hV := interfaceProposedRebasedVerticalFamily_separated_of_localAgreement
    I G hgroups L hLocal
  ∃ H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
    H.lower = L ∧
    H.lower.outerDefects = I.biUnion (fun i => (G i).history.lower.outerDefects) ∧
    H.lower.intermediate = L.intermediate ∧
    HEq H.lower.innerDefects L.innerDefects ∧
    H.lower.finalSurface = L.finalSurface ∧
    HEq H.verticalDefects V ∧
    H.interface = combineAxisDefectFamily n Θ₁ Θ₂ 2 L.finalSurface V hV ∧
    H.excess = ∑ i ∈ I, (G i).history.excess

/-- See the proof of Lemma 3.24 [`lem:interface-components`]. The first conjunct gives connected assigned
footprints and disjoint triangle supports, then deletion and insertion of whole components while
preserving retained states and excesses. The second conjunct is the single-component restriction
of the local encoding, including preservation of the complete three-stage component energy. -/
theorem interfaceComponents_parent :
    (∀ {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
        {hφ : IsMonotoneSurface φ.1} (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ),
      InterfaceComponentsConnectedStatement X ∧
      (∀ keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop,
        InterfaceComponentsDeletionStatement X keep) ∧
      (∀ {ι : Type*} (I : Finset ι)
        (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
        (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          Disjoint (interfaceProposedGroupFootprint (G i))
            (interfaceProposedGroupFootprint (G j))),
        InterfaceProposedGroupsInsertionStatement I G hgroups)) ∧
    (∀ {n Θ₁ Θ₂ : ℕ+} (t : ℝ) (P : Set OrientedReferenceFace)
      (hP : P.Nonempty ∧ ∀ q r, q ∈ P → r ∈ P → PatchFaceReach P q r)
      {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
      (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
      (hφP : P ⊆ orientedReferenceFaces φ.1)
      (hψP : P ⊆ orientedReferenceFaces ψ.1),
      ∃ e : {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ //
          interfaceProposedGroupFootprint G = P} ≃
        {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ ψ hψ //
          interfaceProposedGroupFootprint G = P},
        e = interfaceComponentsLocalExactGroupEquiv
          (φ := φ) (hφ := hφ) P hψ hφP hψP ∧
        (∀ G, interfaceProposedGroupEnergy (e G).1 = interfaceProposedGroupEnergy G.1) ∧
        (∑' G : {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ //
            interfaceProposedGroupFootprint G = P},
            ENNReal.ofReal (Real.exp (-t * interfaceProposedGroupEnergy G.1))) =
          ∑' G : {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ ψ hψ //
            interfaceProposedGroupFootprint G = P},
            ENNReal.ofReal (Real.exp (-t * interfaceProposedGroupEnergy G.1))) := by
  constructor
  · intro n Θ₁ Θ₂ φ hφ X
    refine ⟨?_, ?_⟩
    · exact interfaceComponents_connectedFootprints X
    · refine ⟨?_, ?_⟩
      · intro keep
        exact interfaceComponents_independentDeletion X keep
      · intro ι I G hgroups
        exact interfaceProposedGroups_independentInsertion I G hgroups
  · intro n Θ₁ Θ₂ t P hP φ ψ hφ hψ hφP hψP
    let e := interfaceComponentsLocalExactGroupEquiv
      (φ := φ) (hφ := hφ) P hψ hφP hψP
    have henergy : ∀ G,
        interfaceProposedGroupEnergy (e G).1 = interfaceProposedGroupEnergy G.1 := by
      intro G
      let G' : InterfaceLocalGroupCarrier (φ := φ) (hφ := hφ) P := by
        refine ⟨G.1, ?_⟩
        rw [G.2]
      change interfaceProposedGroupEnergy
        ((interfaceComponentsLocalGroupEquiv (φ := φ) (hφ := hφ) P hψ hφP hψP G').1) =
        interfaceProposedGroupEnergy G.1
      exact interfaceComponentsLocalGroupEquiv_energy P hψ hφP hψP G'
    refine ⟨e, rfl, henergy, ?_⟩
    calc
      _ = ∑' G : {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ //
          interfaceProposedGroupFootprint G = P},
          ENNReal.ofReal (Real.exp (-t * interfaceProposedGroupEnergy (e G).1)) := by
        apply tsum_congr
        intro G
        rw [henergy G]
      _ = ∑' G : {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ ψ hψ //
          interfaceProposedGroupFootprint G = P},
          ENNReal.ofReal (Real.exp (-t * interfaceProposedGroupEnergy G.1)) :=
        e.tsum_eq (fun G =>
          ENNReal.ofReal (Real.exp (-t * interfaceProposedGroupEnergy G.1)))

end
end TiltedIsing.Impl.Interface

end

/-!
## `lem:interface-components`

```lean
theorem interfaceComponents_parent:
 (∀ {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
 {hφ : IsMonotoneSurface φ.1} (X: CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ),
 InterfaceComponentsConnectedStatement X ∧
 (∀ keep: (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop,
 InterfaceComponentsDeletionStatement X keep) ∧
 (∀ {ι : Type*} (I: Finset ι)
 (G: ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
 (hgroups: ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
 Disjoint (interfaceProposedGroupFootprint (G i))
 (interfaceProposedGroupFootprint (G j))),
 InterfaceProposedGroupsInsertionStatement I G hgroups)) ∧
 (∀ {n Θ₁ Θ₂ : ℕ+} (t: ℝ) (P: Set OrientedReferenceFace)
 (hP: P.Nonempty ∧ ∀ q r, q ∈ P → r ∈ P → PatchFaceReach P q r)
 {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
 (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
 (hφP: P ⊆ orientedReferenceFaces φ.1)
 (hψP: P ⊆ orientedReferenceFaces ψ.1),
 ∃ e: {G: @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ //
 interfaceProposedGroupFootprint G = P} ≃
 {G: @InterfaceProposedGroupHistory n Θ₁ Θ₂ ψ hψ //
 interfaceProposedGroupFootprint G = P},
 e = interfaceComponentsLocalExactGroupEquiv
 (φ := φ) (hφ := hφ) P hψ hφP hψP ∧
 (∀ G, interfaceProposedGroupEnergy (e G).1 = interfaceProposedGroupEnergy G.1) ∧
 (∑' G: {G: @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ //
 interfaceProposedGroupFootprint G = P},
 ENNReal.ofReal (Real.exp (-t * interfaceProposedGroupEnergy G.1))) =
 ∑' G: {G: @InterfaceProposedGroupHistory n Θ₁ Θ₂ ψ hψ //
 interfaceProposedGroupFootprint G = P},
 ENNReal.ofReal (Real.exp (-t * interfaceProposedGroupEnergy G.1)))
```

* The first conjunct quantifies every complete three-stage history. `InterfaceComponentsConnectedStatement`
 expands to connected assigned footprints and disjoint triangle supports (the proof of Lemma 3.24 [`lem:interface-components`]).
* `keep` selects whole base-overlap components for deletion; the returned complete history carries
 the retained states and the exact lower and full excess identities in
 `InterfaceComponentsDeletionStatement` (the proof of Lemma 3.24 [`lem:interface-components`]).
* `I`, `G`, and `hgroups` are the finite family of proposed components and their disjoint assigned
 footprints; `InterfaceProposedGroupsInsertionStatement` preserves the recomputed stages and adds
 their excesses (the proof of Lemma 3.24 [`lem:interface-components`]).
* The second conjunct carries the quantifiers `t`, nonempty connected `P`, and both monotone
 references with the same prescribed periods containing `P`.
* The exact-footprint subtype is the parent's single-component locality restriction; its Equiv is
 explicitly identified with the restriction of the component transport and preserves the full
 allocated energy. The final sum equality is the equality of `c^I_t(P)` over the two references,
 obtained by reindexing with that Equiv. The collection-level Equiv in
 `interfaceComponents_localEncoding` also preserves the component decomposition and each
 footprint (the proof of Lemma 3.24 [`lem:interface-components`]).
-/
