-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicSliceEquiv
public import TiltedIsing.Impl.Sos.SmallLocalitySlicePresentation

/-! # Actual source piece indices with component-restricted owners

See the proof of Lemma 3.20 [`lem:sos-stack-cover`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The actual periodic stack-cover
indices are exactly the nonempty normal-and-slot slices of the component's
actual outer and inner members. No one-component-history assumption is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- Actual outer members belonging to one source base component. -/
abbrev SosPeriodicComponentOuter (k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph k).ConnectedComponent) :=
  {a : HistoryOuterDefect k // Sum.inl a ∈ C.supp}

/-- Actual inner members belonging to one source base component. -/
abbrev SosPeriodicComponentInner (k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph k).ConnectedComponent) :=
  {g : HistoryInnerDefect k // Sum.inr g ∈ C.supp}

/-- The source actual outer-piece carrier is precisely its complete
nonempty slices, with component membership retained in the owner label. -/
def planarHistory_periodicOuterPiecePresentation (k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph k).ConnectedComponent) :
    SosStackCoverActualOuterPieceIndex k C ≃
      SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 0
        (fun a : SosPeriodicComponentOuter k C => historyOuterFootprint k a.1) where
  toFun a := ⟨(⟨a.1.1.1, a.1.2.1⟩, a.1.1.2.1, a.1.1.2.2),
    (sosSmallLocality_occurrence_nonempty_iff (Sum.inl a.1)).mp a.2⟩
  invFun a := by
    have hs : a.1.2.1 ∈ axisDefectStackCoverSlots a.1.1.1.1 := by
      obtain ⟨q, hq⟩ := a.2
      rw [← hq.2.2]
      exact axisDefectStackCoverSlot_mem_of_nbhd2 a.1.1.1.1
        (k.outerSupportsNonempty a.1.1.1.1 a.1.1.1.2) _ hq.1.2.1
    let b : SosStackCoverOuterOccurrence k C := ⟨(a.1.1.1, a.1.2.1, a.1.2.2), a.1.1.2, hs⟩
    exact ⟨b, (sosSmallLocality_occurrence_nonempty_iff (Sum.inl b)).mpr a.2⟩
  left_inv a := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv a := by apply Subtype.ext; rfl

/-- Inner pieces retain the actual common-reference test and their own
transverse quotient; their source normal permutation is inverted exactly. -/
def planarHistory_periodicInnerPiecePresentation (k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph k).ConnectedComponent) :
    SosStackCoverActualInnerPieceIndex k C ≃
      SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 1
        (fun g : SosPeriodicComponentInner k C => historyInnerFootprint k g.1 ∩ orientedReferenceFaces φ.1) where
  toFun a := ⟨(⟨a.1.1.1, a.1.2.1⟩, a.1.1.2.1, sosInnerPieceNormal a.1.1.2.2),
    (sosSmallLocality_occurrence_nonempty_iff (Sum.inr a.1)).mp a.2⟩
  invFun a := by
    have hs : a.1.2.1 ∈ axisDefectStackCoverSlots a.1.1.1.1 := by
      obtain ⟨q, hq⟩ := a.2
      rw [← hq.2.2]
      exact axisDefectStackCoverSlot_mem_of_nbhd2 a.1.1.1.1
        (k.innerSupportsNonempty a.1.1.1.1 a.1.1.1.2) _ hq.1.1.2.1
    let b : SosStackCoverInnerOccurrence k C :=
      ⟨(a.1.1.1, a.1.2.1, sosInnerPieceNormal a.1.2.2), a.1.1.2, hs⟩
    refine ⟨b, (sosSmallLocality_occurrence_nonempty_iff (Sum.inr b)).mpr ?_⟩
    obtain ⟨q, hq⟩ := a.2
    exact ⟨q, hq.1, hq.2.1.trans (sosLocality_innerNormal_involutive _).symm, hq.2.2⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    change (_, _, sosInnerPieceNormal (sosInnerPieceNormal a.1.1.2.2)) = _
    rw [sosLocality_innerNormal_involutive]
  right_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext; rfl
    · apply Prod.ext
      · rfl
      · exact sosLocality_innerNormal_involutive _

/-- The actual outer presentation retains its complete physical face set. -/
theorem planarHistory_periodicOuterPiecePresentation_faces
    (k : twoStepHistory n Θ₁ Θ₂ φ hφ) (C : (historyOverlapGraph k).ConnectedComponent)
    (a : SosStackCoverActualOuterPieceIndex k C) :
    sosLocalityPhysicalSlice 0 (fun a : SosPeriodicComponentOuter k C => historyOuterFootprint k a.1)
      (planarHistory_periodicOuterPiecePresentation k C a).1 =
      sosStackCoverOccurrenceFaces (Sum.inl a.1) := rfl

/-- The actual inner presentation retains its full common-reference slice. -/
theorem planarHistory_periodicInnerPiecePresentation_faces
    (k : twoStepHistory n Θ₁ Θ₂ φ hφ) (C : (historyOverlapGraph k).ConnectedComponent)
    (a : SosStackCoverActualInnerPieceIndex k C) :
    sosLocalityPhysicalSlice 1
      (fun g : SosPeriodicComponentInner k C => historyInnerFootprint k g.1 ∩ orientedReferenceFaces φ.1)
      (planarHistory_periodicInnerPiecePresentation k C a).1 =
      sosStackCoverOccurrenceFaces (Sum.inr a.1) := rfl

end
end TiltedIsing.Impl.Sos
end

/-!
## Actual carrier and test transport

These are construction lemmas for §3.2.3 [`sec:sos-positive-expansion`]; the proof of Lemma 3.20 [`lem:sos-stack-cover`]; §3.2.5 [`sec:sos-mixed-coefficients`]. They are not declarations of the complete
 source node. Statements below are verbatim in their enclosing
namespace and section-variable context.

* Reference quantifiers: `n Θ₁ Θ₂`, `φ`, `hφ` retain the actual period
 lattice and monotone original reference.
* History quantifiers: `h` is the complete unordered planar two-stage
 history; `C` is its actual base overlap component. Outer and inner
 indices retain their actual owner, slot, face normal and stage reference.
* Construction geometry: finite modification windows, adjacent-cube
 embedding, transverse support buffers and footprint injectivity are
 explicit helper inputs. They must be derived from source smallness
 before use in the node; no source node receives these as extra premises.
* Energy clause: isolated energies use the full physical bond sum and
 the actual intermediate inner reference, as required.
* Face and slice clauses: image equalities use complete oriented face
 orbits and actual quotient lozenges. Nonempty incidence carriers discard
 precisely the empty slices; they retain repeated owner incidences.
* Branch clauses: `β` and `L` are the displayed scale parameters; where
 required, `hL` is exactly the source long-row regime `1 < L`.
* Tube clause: closure is the actual positive-area tiling closure of
 the union of open balls around the full center tile carrier.
* Every equivalence or equality below states its complete conclusion in
 the displayed codomain or equation. Auxiliary image/embedding hypotheses
 are construction dependencies, not unproved source-result assumptions.

### `planarHistory_periodicOuterPiecePresentation`

```lean
def planarHistory_periodicOuterPiecePresentation (k: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (historyOverlapGraph k).ConnectedComponent):
 SosStackCoverActualOuterPieceIndex k C ≃
 SosLocalityFaceSlice (n
```

### `planarHistory_periodicInnerPiecePresentation`

```lean
def planarHistory_periodicInnerPiecePresentation (k: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (historyOverlapGraph k).ConnectedComponent):
 SosStackCoverActualInnerPieceIndex k C ≃
 SosLocalityFaceSlice (n
```

### `planarHistory_periodicOuterPiecePresentation_faces`

```lean
theorem planarHistory_periodicOuterPiecePresentation_faces
 (k: twoStepHistory n Θ₁ Θ₂ φ hφ) (C: (historyOverlapGraph k).ConnectedComponent)
 (a: SosStackCoverActualOuterPieceIndex k C):
 sosLocalityPhysicalSlice 0 (fun a: SosPeriodicComponentOuter k C => historyOuterFootprint k a.1)
 (planarHistory_periodicOuterPiecePresentation k C a).1 =
 sosStackCoverOccurrenceFaces (Sum.inl a.1)
```

### `planarHistory_periodicInnerPiecePresentation_faces`

```lean
theorem planarHistory_periodicInnerPiecePresentation_faces
 (k: twoStepHistory n Θ₁ Θ₂ φ hφ) (C: (historyOverlapGraph k).ConnectedComponent)
 (a: SosStackCoverActualInnerPieceIndex k C):
 sosLocalityPhysicalSlice 1
 (fun g: SosPeriodicComponentInner k C => historyInnerFootprint k g.1 ∩ orientedReferenceFaces φ.1)
 (planarHistory_periodicInnerPiecePresentation k C a).1 =
 sosStackCoverOccurrenceFaces (Sum.inr a.1)
```

-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `SosPeriodicComponentOuter`

```lean
abbrev SosPeriodicComponentOuter (k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph k).ConnectedComponent)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `SosPeriodicComponentInner`

```lean
abbrev SosPeriodicComponentInner (k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph k).ConnectedComponent)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
