-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityPlanarFinite
public import TiltedIsing.Impl.Sos.SmallLocalityEnergy
public import TiltedIsing.Impl.Sos.PlanarHistoryAdmissible

/-! # Finite planar histories without window multiplicity, Definition 3.13 [`def:two-step-history`]; Definition 3.14 [`def:history-footprint`]; §3.2.3 [`sec:sos-positive-expansion`].
A state is its spin field, with a proof of finite modification. A history
stores unordered outer and inner families and the two patch identities.
There is no window or torus-realization label in this carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- A physical spin field differing from the planar reference at finitely
many cubes; the finite support is a property, not another counting index. -/
abbrev SosFinitePlanarState (φ : Cube → Bool) :=
  {σ : Cube → Bool // {c | σ c ≠ φ c}.Finite}

/-- The actual finite one-step candidates, with support determined by the
two spin fields, and the retained vertical order (Definition 3.13 [`def:two-step-history`]). -/
abbrev SosFinitePlanarDefect (i : Fin 3) (τ : Cube → Bool) :=
  {σ : SosFinitePlanarState τ // tetris i σ.1 = τ ∧ AntitoneIn 2 σ.1 ∧
    (axisDefectSupport i σ.1 τ).Nonempty ∧
    SqStarConnected (axisDefectSupport i σ.1 τ)}

/-- Compatibility for actual finite planar defects (Definition 3.14 [`def:history-footprint`]). -/
def SosFinitePlanarSeparated {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (SosFinitePlanarDefect i τ)) : Prop :=
  ∀ d ∈ F, ∀ e ∈ F, d ≠ e →
    ∀ x ∈ axisDefectSupport i d.1.1 τ, ∀ y ∈ axisDefectSupport i e.1.1 τ,
      ¬ (x = y ∨ SqStarAdj x y)

/-- The full patch equation, both on selected fibers and on their exterior.
No decomposition witness is added to the spin field (Definition 3.14 [`def:history-footprint`]). -/
def SosFinitePlanarRealizes {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (SosFinitePlanarDefect i τ)) (σ : Cube → Bool) : Prop :=
  (∀ d ∈ F, ∀ c, axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ → σ c = d.1.1 c) ∧
    (∀ c, (∀ d ∈ F, axisPlanePoint i c ∉ axisDefectSupport i d.1.1 τ) → σ c = τ c)

/-- Actual finite planar two-step histories. Periods and localization windows
are absent; the intermediate is the reference for every inner defect.
The source sorting constraints and both patch equations hold on all cubes. -/
structure SosFinitePlanarHistory (φ : PlanarFootprintReference) where
  intermediate : SosFinitePlanarState φ.spin
  finalState : SosFinitePlanarState φ.spin
  spinConstraints : SosLocalHistorySpinConstraints φ.spin intermediate.1 finalState.1
  outerDefects : Finset (SosFinitePlanarDefect 0 φ.spin)
  outerSeparated : SosFinitePlanarSeparated outerDefects
  outerPatch : SosFinitePlanarRealizes outerDefects intermediate.1
  innerDefects : Finset (SosFinitePlanarDefect 1 intermediate.1)
  innerSeparated : SosFinitePlanarSeparated innerDefects
  innerPatch : SosFinitePlanarRealizes innerDefects finalState.1

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- The actual changed cubes of an intermediate or isolated state. -/
def changes {τ : Cube → Bool} (σ : SosFinitePlanarState τ) : Finset Cube :=
  σ.2.toFinset

/-- A canonical common modification window. Its size is not an energy cutoff
and the window is not included in the history's equality or counting data. -/
def modificationWindow (h : SosFinitePlanarHistory φ) : Finset Cube :=
  changes h.intermediate ∪ changes h.finalState ∪
    h.outerDefects.biUnion (fun d => changes d.1) ∪
    h.innerDefects.biUnion (fun d => changes d.1)

/-- Every stored spin field equals its reference outside the same finite
window. Inner isolated states equal the planar reference there because
their intermediate reference does ( finite-window representation). -/
theorem outside_modificationWindow (h : SosFinitePlanarHistory φ) (c : Cube)
    (hc : c ∉ h.modificationWindow) :
    h.intermediate.1 c = φ.spin c ∧ h.finalState.1 c = φ.spin c ∧
    (∀ d ∈ h.outerDefects, d.1.1 c = φ.spin c) ∧
    (∀ d ∈ h.innerDefects, d.1.1 c = φ.spin c) := by
  have hh : c ∉ changes h.intermediate ∧ c ∉ changes h.finalState ∧
      (∀ d ∈ h.outerDefects, c ∉ changes d.1) ∧
      (∀ d ∈ h.innerDefects, c ∉ changes d.1) := by
    simpa only [modificationWindow, Finset.mem_union, Finset.mem_biUnion,
      not_or, not_exists, not_and, and_assoc] using hc
  have hH : h.intermediate.1 c = φ.spin c := by
    simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hh.1
  refine ⟨hH, ?_, ?_, ?_⟩
  · simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hh.2.1
  · intro d hd
    simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hh.2.2.1 d hd
  · intro d hd
    have he : d.1.1 c = h.intermediate.1 c := by
      simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hh.2.2.2 d hd
    exact he.trans hH

/-- Actual defects retain their stage as a sum label. -/
abbrev Defect (h : SosFinitePlanarHistory φ) := ↥h.outerDefects ⊕ ↥h.innerDefects

/-- Full physical outer footprint, with unsaturated planar support. -/
def outerFootprint (h : SosFinitePlanarHistory φ) (a : ↥h.outerDefects) :
    Set OrientedReferenceFace :=
  axisReferenceFootprint 0 φ.spin (nbhd2 (axisDefectSupport 0 a.1.1.1 φ.spin))

/-- Inner footprint in its actual intermediate reference. -/
def innerFootprint (h : SosFinitePlanarHistory φ) (g : ↥h.innerDefects) :
    Set OrientedReferenceFace :=
  axisReferenceFootprint 1 h.intermediate.1
    (nbhd2 (axisDefectSupport 1 g.1.1.1 h.intermediate.1))

/-- Full creating-owner carrier, including all outer owners (Definition 3.14 [`def:history-footprint`]). -/
def faceCarrier (h : SosFinitePlanarHistory φ) (q : OrientedReferenceFace) :
    Set OrientedReferenceFace :=
  sosLocalityFaceCarrier h.outerDefects φ.spin h.intermediate.1
    (fun d => d.1.1) (fun d => axisDefectSupport 0 d.1.1 φ.spin) q

/-- Source carried inner footprint: union over all intermediate faces. -/
def carriedFootprint (h : SosFinitePlanarHistory φ) (g : ↥h.innerDefects) :
    Set OrientedReferenceFace := ⋃ q ∈ h.innerFootprint g, h.faceCarrier q

/-- Assign outer and carried inner footprints, retaining directional labels. -/
def assignedFootprint (h : SosFinitePlanarHistory φ) : h.Defect → Set OrientedReferenceFace :=
  Sum.elim h.outerFootprint h.carriedFootprint

/-- Base component graph of the physical carried footprints (Definition 3.14 [`def:history-footprint`]). -/
def overlapGraph (h : SosFinitePlanarHistory φ) : SimpleGraph h.Defect where
  Adj a b := a ≠ b ∧ (h.assignedFootprint a ∩ h.assignedFootprint b).Nonempty
  symm := ⟨fun _ _ hab => ⟨hab.1.symm, by simpa [Set.inter_comm] using hab.2⟩⟩
  loopless := ⟨fun _ haa => haa.1 rfl⟩

/-- Source isolated excess; inner defects are measured against the actual
intermediate, rather than against the original reference. -/
def defectExcess (h : SosFinitePlanarHistory φ) : h.Defect → ℝ
  | .inl a => (∑' b : Bond, sosLocalityBondWeight a.1.1.1 φ.spin b : ℤ)
  | .inr g => (∑' b : Bond, sosLocalityBondWeight g.1.1.1 h.intermediate.1 b : ℤ)

/-- Allocates the actual isolated energies to their component members. -/
def componentExcess (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) : ℝ :=
  ∑ d : h.Defect, if d ∈ C.supp then h.defectExcess d else 0

end SosFinitePlanarHistory

end
end TiltedIsing.Impl.Sos
end

/-!
## Finite planar history carrier 

Lean declaration, verbatim:

```lean
structure SosFinitePlanarHistory (φ : PlanarFootprintReference) where
 intermediate: SosFinitePlanarState φ.spin
 finalState: SosFinitePlanarState φ.spin
 spinConstraints: SosLocalHistorySpinConstraints φ.spin intermediate.1 finalState.1
 outerDefects: Finset (SosFinitePlanarDefect 0 φ.spin)
 outerSeparated: SosFinitePlanarSeparated outerDefects
 outerPatch: SosFinitePlanarRealizes outerDefects intermediate.1
 innerDefects: Finset (SosFinitePlanarDefect 1 intermediate.1)
 innerSeparated: SosFinitePlanarSeparated innerDefects
 innerPatch: SosFinitePlanarRealizes innerDefects finalState.1

```

* Reference: `φ : PlanarFootprintReference` is an actual planar monotone
 reference. No periodic-realization label is part of a history.
* Outer/intermediate/inner/final data (Definition 3.13 [`def:two-step-history`]): `outerDefects`,
 `intermediate`, `innerDefects`, `finalState`. The inner family's type
 depends on the actual intermediate spin field.
* Finiteness: `SosFinitePlanarState` asserts finite physical spin changes;
 `Finset` records each unordered family once. The common finite window
 is derived by `outside_modificationWindow`, not stored as a count index.
* Sorting and retained orders: `spinConstraints` expands to
 `tetris 0 H = φ.spin ∧ tetris 1 F = H ∧ AntitoneIn 1 H ∧
 AntitoneIn 2 H ∧ AntitoneIn 2 F`.
* Source one-step candidates: `SosFinitePlanarDefect` includes its sorting
 equation, vertical order, nonempty actual support and star connectivity.
* Compatibility and both patch identities: `outerSeparated`, `outerPatch`,
 `innerSeparated`, `innerPatch`; equations are tested on all cubes.
* Carried footprints (Definition 3.14 [`def:history-footprint`]): `outerFootprint`, `innerFootprint`,
 `faceCarrier`, `carriedFootprint`, `assignedFootprint`, `overlapGraph`.
 The creating-owner union retains every owner and the occupied-side label.
* allocation: `defectExcess` uses actual isolated modifications, with
 the intermediate reference for inner defects; `componentExcess` sums
 exactly the members of the component.
* Scope: this is a direct finite-history carrier. Its common window is
 history-dependent. Exhaustive confinement at fixed enlarged union and
 transport to the periodic carrier are separate assertions, not premises
 built into this declaration or proved by its finite-window lemma.
-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `SosFinitePlanarState`

```lean
abbrev SosFinitePlanarState (φ : Cube → Bool)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `SosFinitePlanarDefect`

```lean
abbrev SosFinitePlanarDefect (i: Fin 3) (τ : Cube → Bool)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `SosFinitePlanarSeparated`

```lean
def SosFinitePlanarSeparated {i: Fin 3} {τ : Cube → Bool}
 (F: Finset (SosFinitePlanarDefect i τ)): Prop
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `SosFinitePlanarRealizes`

```lean
def SosFinitePlanarRealizes {i: Fin 3} {τ : Cube → Bool}
 (F: Finset (SosFinitePlanarDefect i τ)) (σ : Cube → Bool): Prop
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `changes`

```lean
def changes {τ : Cube → Bool} (σ : SosFinitePlanarState τ): Finset Cube
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `modificationWindow`

```lean
def modificationWindow (h: SosFinitePlanarHistory φ): Finset Cube
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `outside_modificationWindow`

```lean
theorem outside_modificationWindow (h: SosFinitePlanarHistory φ) (c: Cube)
 (hc: c ∉ h.modificationWindow):
 h.intermediate.1 c = φ.spin c ∧ h.finalState.1 c = φ.spin c ∧
 (∀ d ∈ h.outerDefects, d.1.1 c = φ.spin c) ∧
 (∀ d ∈ h.innerDefects, d.1.1 c = φ.spin c)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `Defect`

```lean
abbrev Defect (h: SosFinitePlanarHistory φ)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `outerFootprint`

```lean
def outerFootprint (h: SosFinitePlanarHistory φ) (a: ↥h.outerDefects):
 Set OrientedReferenceFace
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `innerFootprint`

```lean
def innerFootprint (h: SosFinitePlanarHistory φ) (g: ↥h.innerDefects):
 Set OrientedReferenceFace
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `faceCarrier`

```lean
def faceCarrier (h: SosFinitePlanarHistory φ) (q: OrientedReferenceFace):
 Set OrientedReferenceFace
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `carriedFootprint`

```lean
def carriedFootprint (h: SosFinitePlanarHistory φ) (g: ↥h.innerDefects):
 Set OrientedReferenceFace
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `assignedFootprint`

```lean
def assignedFootprint (h: SosFinitePlanarHistory φ): h.Defect → Set OrientedReferenceFace
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `overlapGraph`

```lean
def overlapGraph (h: SosFinitePlanarHistory φ): SimpleGraph h.Defect where
 Adj a b
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `defectExcess`

```lean
def defectExcess (h: SosFinitePlanarHistory φ): h.Defect → ℝ
 | .inl a => (∑' b: Bond, sosLocalityBondWeight a.1.1.1 φ.spin b: ℤ)
 | .inr g => (∑' b: Bond, sosLocalityBondWeight g.1.1.1 h.intermediate.1 b: ℤ)

/-- allocates the actual isolated energies to their component members. -/
def componentExcess (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent): ℝ
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `componentExcess`

```lean
def componentExcess (h: SosFinitePlanarHistory φ)
 (C: h.overlapGraph.ConnectedComponent): ℝ
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
