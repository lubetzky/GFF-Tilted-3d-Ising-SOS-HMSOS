-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.TwoStepHistory
public import TiltedIsing.Impl.Interface.ThirdStageFootprint
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Oriented footprints and components of two-step histories

The common-lift convention of Definition 3.14 [`def:history-footprint`] retains the occupied-side
label on every face. The supports stay in their direction-specific
transverse tori; no identification of the two transverse planes is made.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- Dots and complete walls on a transverse neighborhood, in sorting direction `i`
(Definition 3.14 [`def:history-footprint`]). This is the physical-coordinate version of the
dot-and-wall footprint, keeping all oriented walls on the common lift. -/
def axisReferenceFootprint (i : Fin 3) (σ : Cube → Bool) (N : Set Square) :
    Set OrientedReferenceFace :=
  {q | q ∈ orientedReferenceFaces σ ∧ axisPlanePoint i q.1.1 ∈ N ∧
    axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ N}

/-- In direction `x₃`, this is exactly the previously proved physical footprint mask. -/
theorem axisReferenceFootprint_vertical (σ : Cube → Bool) (N : Set Square) :
    axisReferenceFootprint 2 σ N = orientedReferenceFaces σ ∩ physicalColumnFootprintMask N := by
  ext q
  rcases q with ⟨⟨c, j⟩, b⟩
  fin_cases j <;>
    simp [axisReferenceFootprint, physicalColumnFootprintMask, axisPlanePoint,
      TiltedIsing.unitVec, squareOfCube, and_assoc, and_left_comm, and_comm]

/-- Removed oriented faces of an individual inverse-step defect (Definition 3.14 [`def:history-footprint`]).
Reversing a face removes its old label and adds its new label. -/
def axisDefectRemovedFaces {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) : Set OrientedReferenceFace :=
  orientedReferenceFaces φ \ orientedReferenceFaces d.configuration

/-- Added oriented faces of an individual inverse-step defect (Definition 3.14 [`def:history-footprint`]). -/
def axisDefectAddedFaces {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) : Set OrientedReferenceFace :=
  orientedReferenceFaces d.configuration \ orientedReferenceFaces φ

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Outer defects, without artificial ordering or duplicate labels (Definition 3.14 [`def:history-footprint`]). -/
abbrev HistoryOuterDefect (h : twoStepHistory n Θ₁ Θ₂ φ hφ) := ↥h.outerDefects

/-- Inner defects in their separate transverse torus (Definition 3.14 [`def:history-footprint`]). -/
abbrev HistoryInnerDefect (h : twoStepHistory n Θ₁ Θ₂ φ hφ) := ↥h.innerDefects

/-- `P_α` on the original physical-coordinate lift (Definition 3.14 [`def:history-footprint`]). -/
def historyOuterFootprint (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (a : HistoryOuterDefect h) : Set OrientedReferenceFace :=
  axisReferenceFootprint 0 φ.1 (nbhd2 (axisSupportLift 0 a.val.support))

/-- The carrier relation of Definition 3.14 [`def:history-footprint`], written without making an arbitrary
choice of a creating defect. The singleton is present exactly for an unchanged face;
the other term is the union of the creating defects' outer footprints. Uniqueness
of the creating defect identifies it with the source's two-case formula. -/
def historyFaceCarrier (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (q : OrientedReferenceFace) : Set OrientedReferenceFace :=
  {r | r = q ∧ q ∈ orientedReferenceFaces h.intermediate ∩ orientedReferenceFaces φ.1} ∪
    {r | ∃ a : HistoryOuterDefect h,
      q ∈ axisDefectAddedFaces a.val ∧ r ∈ historyOuterFootprint h a}

/-- Inner footprint `Q_γ` on the intermediate surface, before carrying to the final
reference (Definition 3.14 [`def:history-footprint`]). Physical face labels retain all folds. -/
def historyInnerFootprint (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : HistoryInnerDefect h) : Set OrientedReferenceFace :=
  axisReferenceFootprint 1 h.intermediate (nbhd2 (axisSupportLift 1 g.val.support))

/-- `R_γ`, the union of carriers of inner-footprint faces (Definition 3.14 [`def:history-footprint`]). -/
def historyCarriedFootprint (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : HistoryInnerDefect h) : Set OrientedReferenceFace :=
  ⋃ q ∈ historyInnerFootprint h g, historyFaceCarrier h q

/-- The defects of a two-step history form the disjoint union of its two actual
families (Definition 3.14 [`def:history-footprint`]). -/
abbrev HistoryDefect (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :=
  HistoryOuterDefect h ⊕ HistoryInnerDefect h

/-- Assign `P_α` to an outer defect and `R_γ` to an inner defect (Definition 3.14 [`def:history-footprint`]). -/
def historyAssignedFootprint (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    HistoryDefect h → Set OrientedReferenceFace :=
  Sum.elim (historyOuterFootprint h) (historyCarriedFootprint h)

/-- Join distinct defects exactly when their assigned footprints share a reference
plaquette (Definition 3.14 [`def:history-footprint`]). -/
def historyOverlapGraph (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    SimpleGraph (HistoryDefect h) where
  Adj a b := a ≠ b ∧ (historyAssignedFootprint h a ∩ historyAssignedFootprint h b).Nonempty
  symm := ⟨by
    intro a b hab
    exact ⟨hab.1.symm, by simpa [Set.inter_comm] using hab.2⟩⟩
  loopless := ⟨fun a ha => ha.1 rfl⟩

/-- `def:history-footprint`: a history component is a connected component of the
actual defect overlap graph; its footprint is the union of all assigned footprints
in that component (Definition 3.14 [`def:history-footprint`]). The preceding definitions supply `P_α`,
`A_α⁻`, `A_α⁺`, `C_H`, `Q_γ`, and `R_γ` on the same oriented common lift. -/
def historyFootprint (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) : Set OrientedReferenceFace :=
  ⋃ d ∈ C.supp, historyAssignedFootprint h d

/-- Every carrier lies on the original reference, including at faces outside the
intermediate surface. This assertion does not rely on choosing a creating defect. -/
theorem historyFaceCarrier_subset (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (q : OrientedReferenceFace) : historyFaceCarrier h q ⊆ orientedReferenceFaces φ.1 := by
  rintro r (hr | hr)
  · exact hr.1 ▸ hr.2.2
  · obtain ⟨a, _, hr⟩ := hr
    exact hr.1

/-- Every inner carried footprint lies on the final reference (§3.2 [`sec:sos`]). -/
theorem historyCarriedFootprint_subset (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : HistoryInnerDefect h) : historyCarriedFootprint h g ⊆ orientedReferenceFaces φ.1 := by
  intro r hr
  obtain ⟨q, _, hr⟩ := Set.mem_iUnion₂.mp hr
  exact historyFaceCarrier_subset h q hr

/-- Assigned footprints are subsets of the original reference (§3.2 [`sec:sos`]). -/
theorem historyAssignedFootprint_subset (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : HistoryDefect h) : historyAssignedFootprint h d ⊆ orientedReferenceFaces φ.1 := by
  cases d with
  | inl a => exact fun _ hr => hr.1
  | inr g => exact historyCarriedFootprint_subset h g

/-- Component footprints lie on the original reference (§3.2 [`sec:sos`]). -/
theorem historyFootprint_subset (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    historyFootprint h C ⊆ orientedReferenceFaces φ.1 := by
  intro r hr
  obtain ⟨d, _, hr⟩ := Set.mem_iUnion₂.mp hr
  exact historyAssignedFootprint_subset h d hr

/-- Different overlap components cannot share an oriented reference face. -/
theorem historyFootprint_disjoint (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C D : (historyOverlapGraph h).ConnectedComponent) (hne : C ≠ D) :
    Disjoint (historyFootprint h C) (historyFootprint h D) := by
  apply Set.disjoint_left.mpr
  intro q hqC hqD
  obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.mp hqC
  obtain ⟨b, hb, hqb⟩ := Set.mem_iUnion₂.mp hqD
  have heq : a = b → False := by
    intro hab
    subst b
    exact hne ((SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp ha |>.symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff D a).mp hb))
  have hadj : (historyOverlapGraph h).Adj a b := ⟨heq, q, hqa, hqb⟩
  have hbC := C.mem_supp_of_adj_mem_supp ha hadj
  exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff C b).mp hbC).symm.trans
    ((SimpleGraph.ConnectedComponent.mem_supp_iff D b).mp hb))

end TiltedIsing.Impl.Interface

/-!
## Statement

```lean
def historyFootprint (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) : Set OrientedReferenceFace
```

* Fixed final monotone periodic reference: implicit `n Θ₁ Θ₂ φ hφ` and `h`.
* Actual two-step history and intermediate surface: `h : twoStepHistory ...`, with `h.intermediate`.
* Outer footprints `P_α`: `historyOuterFootprint`; its neighborhood uses the outer direction-0 torus.
* Removed and added oriented faces: `axisDefectRemovedFaces`, `axisDefectAddedFaces`; both are actual differences of oriented reference face sets.
* Face carrier `C_H`: `historyFaceCarrier`; its exact source cases are proved in `HistoryFootprintWellDefined`.
* Inner footprint `Q_γ`: `historyInnerFootprint`, using the distinct direction-1 transverse torus.
* Carried footprint `R_γ`: `historyCarriedFootprint`, the union over all faces in `Q_γ`.
* Assigned footprints: `historyAssignedFootprint`, with outer/inner cases.
* Shared-reference-plaquette graph: `historyOverlapGraph`.
* History components: `C : (historyOverlapGraph h).ConnectedComponent`.
* Union footprint `P`: `historyFootprint h C` is the displayed double union.
* Common-lift oriented convention: `OrientedReferenceFace`, imported unchanged from `ThirdStageFootprint`; reversed faces have distinct side labels.
-/
