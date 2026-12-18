-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryOuterBox
public import TiltedIsing.Impl.Sos.PlanarHistoryInnerBoxSandwich

/-! # Quantitative two-stage confinement of actual finite planar histories

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Common inner faces are in
the actual carried footprint; new ones satisfy the proved outer box bound.
The actual final-state order then gives the second sandwich. Thus one
universal enlargement bounds every stored physical modification.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}
variable (h : SosFinitePlanarHistory φ) (P : Set OrientedReferenceFace)
    (hP : ∀ d, h.assignedFootprint d ⊆ P) (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ P, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)

include hP hbox in
/-- Every full inner reference footprint is in the same universally
expanded prescribed box, including all faces created by the outer stage. -/
theorem innerFootprint_box (g : h.InnerDefect) (q : OrientedReferenceFace)
    (hq : q ∈ h.innerFootprint g) :
    ∀ j : Fin 3, L j - 1 ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j + 1 := by
  by_cases hqφ : q ∈ orientedReferenceFaces φ.spin
  · have hc : q ∈ h.carriedFootprint g :=
      Set.mem_iUnion₂.mpr ⟨q, hq, Or.inl ⟨rfl, hq.1, hqφ⟩⟩
    intro j
    have hb := hbox q (hP (Sum.inr g) hc) j
    omega
  · exact h.outer_newFace_box P (fun a => hP (Sum.inl a)) L U hbox q ⟨hq.1, hqφ⟩

/-- Every final changed sorting fiber is supplied by an actual inner member. -/
theorem final_support_member (v : Square)
    (hv : v ∈ axisDefectSupport 1 h.finalState.1 h.intermediate.1) :
    ∃ d ∈ h.innerDefects, v ∈ axisDefectSupport 1 d.1.1 h.intermediate.1 := by
  rw [axisDefectSupport_eq_changedCube_image] at hv
  obtain ⟨c, hc, rfl⟩ := hv
  by_contra hn
  push_neg at hn
  exact hc (h.innerPatch.2 c hn)

include hP hbox in
/-- Every actual second-stage change is confined by the prescribed
original reference-face box enlarged by one lattice step. -/
theorem final_relative_box (c : Cube) (hc : h.finalState.1 c ≠ h.intermediate.1 c) :
    ∀ j : Fin 3, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1 := by
  let D := (planarHistory_defectSupport_finite
    (⟨h.finalState.1, h.final_relative_finite⟩ : SosFinitePlanarState h.intermediate.1) 1).toFinset
  let Q : Set OrientedReferenceFace :=
    {q | ∀ j : Fin 3, L j - 1 ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j + 1}
  have hdots : ∀ v ∈ nbhd2 (D : Set Square), ∃ z : ℤ,
      h.intermediate.1 (v.1, z, v.2) = true ∧ h.intermediate.1 (v.1, z + 1, v.2) = false ∧
        (((v.1, z, v.2), (1 : Fin 3)), true) ∈ Q := by
    intro v hv
    change v ∈ nbhd2 ((planarHistory_defectSupport_finite
      (⟨h.finalState.1, h.final_relative_finite⟩ : SosFinitePlanarState h.intermediate.1) 1).toFinset : Set Square) at hv
    simp only [Set.Finite.coe_toFinset] at hv
    obtain ⟨w, hw, hdist⟩ := mem_nbhd2_exists hv
    obtain ⟨g, hg, hwg⟩ := h.final_support_member w hw
    exact planarHistory_axisOneDot h.intermediate.1
      (planarHistory_state_ends h.intermediate 1 (φ.ends 1)) h.spinConstraints.2.2.1
      _ Q (fun q hq => h.innerFootprint_box P hP L U hbox ⟨g, hg⟩ q hq) v
      (mem_nbhd2_of_sqStarDist_le hwg hdist)
  apply planarHistory_innerCylinder_box h.intermediate.1 h.finalState.1
    h.spinConstraints.2.2.1 h.spinConstraints.2.2.2.2 D Q hdots _
      (fun j => L j - 1) (fun j => U j + 1) (fun _ hq => hq) c hc
  intro x hx
  have hn : axisPlanePoint 1 x ∉ axisDefectSupport 1 h.finalState.1 h.intermediate.1 := by
    simpa only [D, Set.Finite.coe_toFinset] using hx
  by_contra he
  exact hn (by rw [axisDefectSupport_eq_changedCube_image]; exact ⟨x, he, rfl⟩)

include hP hbox in
/-- An isolated inner change is the same actual final-state change on
its support, hence satisfies exactly the same universal box bound. -/
theorem inner_defect_box (g : h.InnerDefect) (c : Cube)
    (hc : g.1.1.1 c ≠ h.intermediate.1 c) :
    ∀ j : Fin 3, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1 := by
  have hs : axisPlanePoint 1 c ∈ axisDefectSupport 1 g.1.1.1 h.intermediate.1 := by
    rw [axisDefectSupport_eq_changedCube_image]
    exact ⟨c, hc, rfl⟩
  apply h.final_relative_box P hP L U hbox c
  rwa [h.innerPatch.1 g.1 g.2 c hs]

include hP hbox in
/-- The actual final configuration, compared to the original reference,
still lies in the same one-step enlargement. -/
theorem final_box (c : Cube) (hc : h.finalState.1 c ≠ φ.spin c) :
    ∀ j : Fin 3, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1 := by
  by_cases he : h.intermediate.1 c = φ.spin c
  · exact h.final_relative_box P hP L U hbox c (by rwa [he])
  · intro j
    have hb := h.outer_box P (fun a => hP (Sum.inl a)) L U hbox c he j
    omega

include hP hbox in
/-- Quantitative exhaustive confinement of the full intrinsic history
carrier, including both patched states and every isolated stage state. -/
theorem modificationWindow_box (c : Cube) (hc : c ∈ h.modificationWindow) :
    ∀ j : Fin 3, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1 := by
  simp only [modificationWindow, Finset.mem_union, Finset.mem_biUnion] at hc
  rcases hc with ((hc | hc) | ⟨d, hd, hc⟩) | ⟨d, hd, hc⟩
  · have he : h.intermediate.1 c ≠ φ.spin c := by simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hc
    intro j
    have hb := h.outer_box P (fun a => hP (Sum.inl a)) L U hbox c he j
    omega
  · apply h.final_box P hP L U hbox c
    simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hc
  · have he : d.1.1 c ≠ φ.spin c := by simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hc
    intro j
    have hb := h.outer_defect_box P (fun a => hP (Sum.inl a)) L U hbox ⟨d, hd⟩ c he j
    omega
  · apply h.inner_defect_box P hP L U hbox ⟨d, hd⟩ c
    simpa only [changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hc

end SosFinitePlanarHistory
end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryTwoStageBox

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `innerFootprint_box`

```lean
theorem innerFootprint_box (g: h.InnerDefect) (q: OrientedReferenceFace)
 (hq: q ∈ h.innerFootprint g):
 ∀ j: Fin 3, L j - 1 ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j + 1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `final_support_member`

```lean
theorem final_support_member (v: Square)
 (hv: v ∈ axisDefectSupport 1 h.finalState.1 h.intermediate.1):
 ∃ d ∈ h.innerDefects, v ∈ axisDefectSupport 1 d.1.1 h.intermediate.1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `final_relative_box`

```lean
theorem final_relative_box (c: Cube) (hc: h.finalState.1 c ≠ h.intermediate.1 c):
 ∀ j: Fin 3, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `inner_defect_box`

```lean
theorem inner_defect_box (g: h.InnerDefect) (c: Cube)
 (hc: g.1.1.1 c ≠ h.intermediate.1 c):
 ∀ j: Fin 3, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `final_box`

```lean
theorem final_box (c: Cube) (hc: h.finalState.1 c ≠ φ.spin c):
 ∀ j: Fin 3, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `modificationWindow_box`

```lean
theorem modificationWindow_box (c: Cube) (hc: c ∈ h.modificationWindow):
 ∀ j: Fin 3, L j - 1 ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j + 1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
