-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryTwoStageBox
public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicOrbits

/-! # Cutting a periodic support cylinder to its embedded physical sheet

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Transverse period injectivity in a one-step
buffer makes the actual periodic field equal to its reference at every
cut boundary. The resulting full-fiber cut retains the actual coordinate
order, enabling the quantitative planar sandwich without a height cutoff.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- A physical step transverse to the sorting direction is a square-star step. -/
theorem planarHistory_axisPoint_step_adj {i j : Fin 3} (hij : i ≠ j) (c : Cube) :
    SqStarAdj (axisPlanePoint i c) (axisPlanePoint i (stepCube c j)) := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp only [SqStarAdj, axisPlanePoint, stepCube, setCubeCoord, cubeCoord]
    constructor
    · intro heq
      injection heq with h₁ h₂
      all_goals omega
    · norm_num

/-- Keep every spin on selected full sorting fibers, and use the actual
reference on all other fibers. This is a physical sheet cut, not a height sample. -/
def planarHistory_cylinderCut (i : Fin 3) (D : Set Square) (τ H : Cube → Bool) : Cube → Bool :=
  fun c => if axisPlanePoint i c ∈ D then H c else τ c

/-- A point in the embedded buffer but outside the chosen support cannot
belong to a different period copy of that support. -/
theorem planarHistory_not_mem_periodicSupport_of_buffer {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (D V : Set Square) (hDV : D ⊆ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (v : Square) (hv : v ∈ V) (hn : v ∉ D) :
    (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) ∉
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D := by
  rintro ⟨w, hw, he⟩
  exact hn ((hV (hDV hw) hv he) ▸ hw)

/-- Cutting the full actual periodic state to one support sheet preserves
its retained transverse order, because every cut boundary is unchanged. -/
theorem planarHistory_periodicCylinderCut_antitone {n Θ₁ Θ₂ : ℕ+}
    (i j : Fin 3) (hij : i ≠ j) (τ H : Cube → Bool)
    (hτ : AntitoneIn j τ) (hH : AntitoneIn j H)
    (D V : Set Square) (hDV : D ⊆ V)
    (hnear : ∀ x ∈ D, ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (heq : ∀ c, (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∉
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D → H c = τ c) :
    AntitoneIn j (planarHistory_cylinderCut i D τ H) := by
  have hout (c : Cube) (hc : axisPlanePoint i c ∈ V) (hn : axisPlanePoint i c ∉ D) : H c = τ c :=
    heq c (planarHistory_not_mem_periodicSupport_of_buffer i D V hDV hV _ hc hn)
  intro c
  have ha := planarHistory_axisPoint_step_adj hij c
  by_cases hc : axisPlanePoint i c ∈ D
  · by_cases hs : axisPlanePoint i (stepCube c j) ∈ D
    · simpa only [planarHistory_cylinderCut, if_pos hc, if_pos hs] using hH c
    · have he := hout (stepCube c j) (hnear _ hc _ ha) hs
      simpa only [planarHistory_cylinderCut, if_pos hc, if_neg hs, he] using hH c
  · by_cases hs : axisPlanePoint i (stepCube c j) ∈ D
    · have he := hout c (hnear _ hs _ (sqStarGraph.adj_symm ha)) hc
      simpa only [planarHistory_cylinderCut, if_neg hc, if_pos hs, he] using hH c
    · simpa only [planarHistory_cylinderCut, if_neg hc, if_neg hs] using hτ c

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicCylinderCut

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_axisPoint_step_adj`

```lean
theorem planarHistory_axisPoint_step_adj {i j: Fin 3} (hij: i ≠ j) (c: Cube):
 SqStarAdj (axisPlanePoint i c) (axisPlanePoint i (stepCube c j))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_cylinderCut`

```lean
def planarHistory_cylinderCut (i: Fin 3) (D: Set Square) (τ H: Cube → Bool): Cube → Bool
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_not_mem_periodicSupport_of_buffer`

```lean
theorem planarHistory_not_mem_periodicSupport_of_buffer {n Θ₁ Θ₂ : ℕ+} (i: Fin 3)
 (D V: Set Square) (hDV: D ⊆ V)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
 (v: Square) (hv: v ∈ V) (hn: v ∉ D):
 (QuotientAddGroup.mk v: AxisSquareTorus n Θ₁ Θ₂ i) ∉
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicCylinderCut_antitone`

```lean
theorem planarHistory_periodicCylinderCut_antitone {n Θ₁ Θ₂ : ℕ+}
 (i j: Fin 3) (hij: i ≠ j) (τ H: Cube → Bool)
 (hτ : AntitoneIn j τ) (hH: AntitoneIn j H)
 (D V: Set Square) (hDV: D ⊆ V)
 (hnear: ∀ x ∈ D, ∀ y, SqStarAdj x y → y ∈ V)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
 (heq: ∀ c, (QuotientAddGroup.mk (axisPlanePoint i c): AxisSquareTorus n Θ₁ Θ₂ i) ∉
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D → H c = τ c):
 AntitoneIn j (planarHistory_cylinderCut i D τ H)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
