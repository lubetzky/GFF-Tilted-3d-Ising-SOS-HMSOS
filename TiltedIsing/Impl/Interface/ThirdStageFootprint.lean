-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientActivity
public import TiltedIsing.Impl.Tetris.SupportCount
public import TiltedIsing.Impl.Lozenge.Footprint

/-!
# Physical-column footprints for the third interface fiber

The footprints at §3.3.2 [`sec:interface-first-fiber`]; §3.3.3 [`sec:interface-components`],
use the same physical columns on two different reference surfaces. We keep
oriented plaquettes on their common lift, as permitted at Definition 3.14 [`def:history-footprint`].
The extra Boolean labels the occupied side of the bond carrier;
it distinguishes a face from its reversal on a nonmonotone reference.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge

/-- An oriented physical plaquette: a bond and the spin at its lower endpoint.
The other endpoint has the opposite spin (Definition 3.14 [`def:history-footprint`]).
This is a common-lift face label, not a projected lozenge. -/
abbrev OrientedReferenceFace := Bond × Bool

/-- The oriented disagreement faces of a reference configuration on the common lift
(Definition 3.14 [`def:history-footprint`]). -/
def orientedReferenceFaces (σ : Cube → Bool) : Set OrientedReferenceFace :=
  {q | IsReferencePlaquette σ q.1 ∧ σ q.1.1 = q.2}

/-- Give an existing reference plaquette its occupied-side label. -/
def referencePlaquetteOrientation {σ : Cube → Bool}
    (q : ReferencePlaquette σ) : OrientedReferenceFace := (q.1, σ q.1.1)

/-- Every reference plaquette has exactly its own oriented label. -/
theorem referencePlaquetteOrientation_mem {σ : Cube → Bool}
    (q : ReferencePlaquette σ) :
    referencePlaquetteOrientation q ∈ orientedReferenceFaces σ :=
  ⟨q.2, rfl⟩

/-- Forgetting the orientation recovers the bond, so the orientation map does not
identify different reference plaquettes. -/
theorem referencePlaquetteOrientation_injective (σ : Cube → Bool) :
    Function.Injective (referencePlaquetteOrientation (σ := σ)) := by
  intro q r h
  exact Subtype.ext (congrArg Prod.fst h)

/-- The complete physical reference face set is represented, with no missing negative walls. -/
theorem range_referencePlaquetteOrientation (σ : Cube → Bool) :
    Set.range (referencePlaquetteOrientation (σ := σ)) = orientedReferenceFaces σ := by
  ext q
  constructor
  · rintro ⟨r, rfl⟩
    exact referencePlaquetteOrientation_mem r
  · rintro ⟨hq, hs⟩
    exact ⟨⟨q.1, hq⟩, Prod.ext rfl hs⟩

/-- The reference-independent mask selecting dots in `N` and complete walls between two
columns of `N` (§3.3.2 [`sec:interface-first-fiber`]). The coordinates and wall-endpoint
convention are those of the `footprintPlaquettes`. -/
def physicalColumnFootprintMask (N : Set Square) : Set OrientedReferenceFace :=
  {q | match q.1.2 with
    | 0 => squareOfCube q.1.1 ∈ N ∧
        ((squareOfCube q.1.1).1 + 1, (squareOfCube q.1.1).2) ∈ N
    | 1 => squareOfCube q.1.1 ∈ N ∧
        ((squareOfCube q.1.1).1, (squareOfCube q.1.1).2 + 1) ∈ N
    | 2 => squareOfCube q.1.1 ∈ N}

/-- `Q_S(D)=P_S^(3)(D)`: reference dots and complete walls on the two-square neighborhood
of the physical-column support, on the common lift (§3.3.2 [`sec:interface-first-fiber`]).
For `σ = φ` this is the assigned footprint `F_δ` at §3.3.3 [`sec:interface-components`]. Supports are lifted from
the finite transverse quotient, so wrapped and whole-torus supports are retained. -/
def thirdStageFootprint (Q : FiniteTransverseQuotient) (σ : Cube → Bool)
    (D : Set (TransverseQuotientSites Q)) : Set OrientedReferenceFace :=
  orientedReferenceFaces σ ∩ physicalColumnFootprintMask (nbhd2 (quotientSupportLift Q D))

/-- On the positively oriented faces used by the lozenge projection, the physical
mask is exactly `footprintPlaquettes`, rather than a new footprint convention. -/
theorem physicalColumnFootprintMask_eq_footprintPlaquettes
    (σ : Cube → Bool) (N : Set Square) (q : SurfacePlaquette σ) :
    (q.1, true) ∈ physicalColumnFootprintMask N ↔ q ∈ footprintPlaquettes σ N := by
  rfl

/-- Every selected third-stage face belongs to its reference surface. -/
theorem thirdStageFootprint_subset (Q : FiniteTransverseQuotient) (σ : Cube → Bool)
    (D : Set (TransverseQuotientSites Q)) :
    thirdStageFootprint Q σ D ⊆ orientedReferenceFaces σ := Set.inter_subset_left

/-- `prop:interface-positive-budget#footprint-common-faces`,
the proof of Proposition 3.25 [`prop:interface-positive-budget`]. Common faces of `Q_S(D)` and `φ` belong to
`F_δ`; all its other faces belong to `S \ φ`. The proof works for every support and
every pair of references, so no defect or monotonicity premise is needed. -/
theorem interfacePositiveBudget_footprintCommonFaces (Q : FiniteTransverseQuotient)
    (S φ : Cube → Bool) (D : Set (TransverseQuotientSites Q)) :
    thirdStageFootprint Q S D ∩ orientedReferenceFaces φ ⊆ thirdStageFootprint Q φ D ∧
      thirdStageFootprint Q S D \ orientedReferenceFaces φ ⊆
        orientedReferenceFaces S \ orientedReferenceFaces φ := by
  constructor
  · rintro q ⟨⟨_, hmask⟩, hφ⟩
    exact ⟨hφ, hmask⟩
  · rintro q ⟨⟨hS, _⟩, hφ⟩
    exact ⟨hS, hφ⟩

/-- The footprint comparison gives the replacement-patch inclusion of the proof of Proposition 3.25 [`prop:interface-positive-budget`]
as soon as the assigned footprint lies in `W`. -/
theorem thirdStageFootprint_subset_replacementPatch (Q : FiniteTransverseQuotient)
    (S φ : Cube → Bool) (D : Set (TransverseQuotientSites Q))
    (W : Set OrientedReferenceFace) (hW : thirdStageFootprint Q φ D ⊆ W) :
    thirdStageFootprint Q S D ⊆
      (W ∩ orientedReferenceFaces S) ∪ (orientedReferenceFaces S \ orientedReferenceFaces φ) := by
  intro q hq
  by_cases hφ : q ∈ orientedReferenceFaces φ
  · exact Or.inl ⟨hW ((interfacePositiveBudget_footprintCommonFaces Q S φ D).1
      ⟨hq, hφ⟩), hq.1⟩
  · exact Or.inr ⟨hq.1, hφ⟩

end TiltedIsing.Impl.Interface

end

/-!
## `prop:interface-positive-budget#footprint-common-faces`

```lean
theorem interfacePositiveBudget_footprintCommonFaces (Q : FiniteTransverseQuotient)
    (S φ : Cube → Bool) (D : Set (TransverseQuotientSites Q)) :
    thirdStageFootprint Q S D ∩ orientedReferenceFaces φ ⊆ thirdStageFootprint Q φ D ∧
      thirdStageFootprint Q S D \ orientedReferenceFaces φ ⊆
        orientedReferenceFaces S \ orientedReferenceFaces φ
```

* Source reference `S`, final reference `φ`, and physical-column support: the binders `Q S φ D`.
  The physical torus is `Q = tiltedTorusQuotientCarrier n Θ₁ Θ₂`.
* Source third-stage defect: its support is `D`; the assertion holds for every support, so
  no defect-validity or connectedness premise is needed for this geometric assertion.
* Every face of `Q_S(D)` common with `φ`: membership in the intersection in the first clause.
* The common face belongs to `F_δ`: `thirdStageFootprint Q φ D` in that clause.
* Every other face belongs to `S` minus `φ`: the second inclusion, retaining occupied-side labels.
* No constants or extra hypotheses occur.

The mask uses the sorting-column coordinates. Its equality with
`footprintPlaquettes` on positive surface faces is compiled above. Negative walls are retained
by the Boolean side label on `ReferencePlaquette` bonds; no new lozenge carrier is introduced.
The proof is on the common lift, explicitly permitted at Definition 3.14 [`def:history-footprint`], and hence includes
supports that wrap or exhaust the transverse quotient.

```text
'TiltedIsing.Impl.Interface.interfacePositiveBudget_footprintCommonFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
```
-/
