-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryBoxSandwich
public import TiltedIsing.Impl.Sos.PlanarHistoryReferencePatches

/-! # Actual finite history outer confinement in the prescribed face box

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Instantiate the quantitative
sandwich on the complete actual intermediate support. Its boundary dots
come from actual outer family members, so no individual order premise or
extra source confinement hypothesis is required.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- Every changed intermediate cube is in the coordinate box of the
prescribed full outer footprint, with a universal lattice enlargement. -/
theorem outer_box (h : SosFinitePlanarHistory φ) (P : Set OrientedReferenceFace)
    (hP : ∀ a : h.OuterDefect, h.outerFootprint a ⊆ P)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ P, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (c : Cube) (hc : h.intermediate.1 c ≠ φ.spin c) :
    ∀ j : Fin 3, L j ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j := by
  let D := (planarHistory_defectSupport_finite h.intermediate 0).toFinset
  have hτ : AntitoneIn 0 φ.spin := by
    intro c
    apply planarHistory_antitone φ.spin φ.monotone
    simp [stepCube, setCubeCoord, cubeCoord, Prod.le_def]
  have hdots : ∀ v ∈ nbhd2 (D : Set Square), ∃ z : ℤ,
      φ.spin (z, v.1, v.2) = true ∧ φ.spin (z + 1, v.1, v.2) = false ∧
        (((z, v.1, v.2), (0 : Fin 3)), true) ∈ P := by
    intro v hv
    change v ∈ nbhd2 ((planarHistory_defectSupport_finite h.intermediate 0).toFinset : Set Square) at hv
    simp only [Set.Finite.coe_toFinset] at hv
    obtain ⟨w, hw, hdist⟩ := mem_nbhd2_exists hv
    obtain ⟨d, hd, hwd⟩ := h.intermediate_support_member w hw
    exact planarHistory_axisZeroDot φ.spin (φ.ends 0) hτ _ P (hP ⟨d, hd⟩) v
      (mem_nbhd2_of_sqStarDist_le hwd hdist)
  apply planarHistory_outerCylinder_box φ.spin h.intermediate.1 hτ h.spinConstraints.2.2.1
    D P hdots _ L U hbox c hc
  intro x hx
  have hn : axisPlanePoint 0 x ∉ axisDefectSupport 0 h.intermediate.1 φ.spin := by
    simpa only [D, Set.Finite.coe_toFinset] using hx
  by_contra he
  exact hn (by rw [axisDefectSupport_eq_changedCube_image]; exact ⟨x, he, rfl⟩)

/-- Every isolated outer change lies in the same actual reference box,
because the full patch equation identifies it with an intermediate change. -/
theorem outer_defect_box (h : SosFinitePlanarHistory φ) (P : Set OrientedReferenceFace)
    (hP : ∀ a : h.OuterDefect, h.outerFootprint a ⊆ P)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ P, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (a : h.OuterDefect) (c : Cube) (hc : a.1.1.1 c ≠ φ.spin c) :
    ∀ j : Fin 3, L j ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j :=
  h.outer_box P hP L U hbox c (h.outer_change_intermediate a c hc)

/-- Every newly created intermediate face lies within one universal
lattice step of the prescribed outer reference-face box. -/
theorem outer_newFace_box (h : SosFinitePlanarHistory φ) (P : Set OrientedReferenceFace)
    (hP : ∀ a : h.OuterDefect, h.outerFootprint a ⊆ P)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ P, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces h.intermediate.1 \ orientedReferenceFaces φ.spin) :
    ∀ j : Fin 3, L j - 1 ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j + 1 := by
  have hc : h.intermediate.1 q.1.1 ≠ φ.spin q.1.1 ∨
      h.intermediate.1 (q.1.1 + TiltedIsing.unitVec q.1.2) ≠
        φ.spin (q.1.1 + TiltedIsing.unitVec q.1.2) := by
    by_contra hn
    push_neg at hn
    apply hq.2
    refine ⟨?_, hn.1.symm.trans hq.1.2⟩
    change φ.spin q.1.1 ≠ φ.spin (q.1.1 + TiltedIsing.unitVec q.1.2)
    rw [← hn.1, ← hn.2]
    exact hq.1.1
  intro j
  rcases hc with hc | hc
  · have hb := h.outer_box P hP L U hbox _ hc j
    omega
  · have hb := h.outer_box P hP L U hbox _ hc j
    have he : cubeCoord (q.1.1 + TiltedIsing.unitVec q.1.2) j =
        cubeCoord q.1.1 j + if j = q.1.2 then 1 else 0 := by
      generalize q.1.2 = i
      fin_cases j <;> fin_cases i <;> simp [cubeCoord, TiltedIsing.unitVec]
    rw [he] at hb
    split_ifs at hb <;> omega

end SosFinitePlanarHistory
end
end TiltedIsing.Impl.Sos
end

/-!
## Actual finite-history transport

The statements below are verbatim in their enclosing namespace and
section-variable context. They are proved construction declarations;
source thresholds and source-node quantifiers are not replaced by helper
embedding hypotheses.

* `φ`, `ψ` are actual ended monotone planar references. `Q`, `P.tiles`
 denote the finite lozenge pattern. `hQφ`, `hQψ`, `hφ` place it in the
 containing tilings; `hconn` or `P.connected` is exactly connectedness
 of the induced honeycomb graph on its complete triangle support.
* `h`, `a`, `g`, `d`, `C` are actual complete histories, actual unordered
 stage members and actual carried-overlap components. Window and
 realization witnesses are absent from their counting carrier.
* `hR` is the source scale regime `2 ≤ historyRadius β`. Declarations
 named `of_radius` explicitly expose that construction regime. `hL`
 is the source long-row regime when comparing retained periodic rows.
* Finite windows and transverse embedding records are helper construction
 data; they are to be obtained smallness for the source node.
* `K` is the one integral diagonal displacement of a connected lifted
 pattern. `v` is a general physical translation; owner and transverse-slot
 displacements retain each actual sorting axis and face normal.
* `L`, `U`, `hbox` express the coordinate bounding box of actual
 prescribed physical reference faces. `hP` bounds complete assigned
 footprints. Intermediate normal dots and retained state orders supply
 the quantitative sandwiches; their conclusions bound actual changes.
* Every component-energy conclusion uses the physical isolated bond
 sums and the actual intermediate inner reference. Every slice/tube
 conclusion retains the full interval, center carrier and positive-area
 closure. Exact unions remove repeated incidences only at the set level.
* `summandIncluded` is exactly the nonempty connected enlarged graph
 with prescribed exact union. `summandThin` is exactly the source
 high-excess mass threshold, and fat is its complement.
* `SosPlanarHistoryPattern.extendable` is a property, not another
 reference counting label. `sosPlanarEnlargedParts` evaluates the
 literal full/thin/fat history sums in one auxiliary containing reference;
 `eq_literal` and `historyEquiv_data` eliminate that reference choice.

### `outer_box`

```lean
theorem outer_box (h: SosFinitePlanarHistory φ) (P: Set OrientedReferenceFace)
 (hP: ∀ a: h.OuterDefect, h.outerFootprint a ⊆ P)
 (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ P, ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (c: Cube) (hc: h.intermediate.1 c ≠ φ.spin c):
 ∀ j: Fin 3, L j ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j
```

### `outer_defect_box`

```lean
theorem outer_defect_box (h: SosFinitePlanarHistory φ) (P: Set OrientedReferenceFace)
 (hP: ∀ a: h.OuterDefect, h.outerFootprint a ⊆ P)
 (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ P, ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (a: h.OuterDefect) (c: Cube) (hc: a.1.1.1 c ≠ φ.spin c):
 ∀ j: Fin 3, L j ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j
```

### `outer_newFace_box`

```lean
theorem outer_newFace_box (h: SosFinitePlanarHistory φ) (P: Set OrientedReferenceFace)
 (hP: ∀ a: h.OuterDefect, h.outerFootprint a ⊆ P)
 (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ P, ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (q: OrientedReferenceFace)
 (hq: q ∈ orientedReferenceFaces h.intermediate.1 \ orientedReferenceFaces φ.spin):
 ∀ j: Fin 3, L j - 1 ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j + 1
```

-/
