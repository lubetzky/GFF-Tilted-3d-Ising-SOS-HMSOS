-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicFinalBox

/-! # Fixed physical box windows and their support-sheet neighborhoods

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. All windows below depend on the prescribed
reference-face box. They contain the complete changed states and face
representatives, and are never labels in a history sum.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Complete radius-two neighborhoods are monotone in their full support. -/
theorem planarHistory_nbhd2_mono {A B : Set Square} (hAB : A ⊆ B) : nbhd2 A ⊆ nbhd2 B := by
  intro v hv
  obtain ⟨w, hw, hd⟩ := mem_nbhd2_exists hv
  exact mem_nbhd2_of_sqStarDist_le (hAB hw) hd

/-- A unit step has its exact direction-labelled coordinate displacement. -/
theorem planarHistory_cubeCoord_sub_unit (c : Cube) (i j : Fin 3) :
    cubeCoord (c - TiltedIsing.unitVec i) j = cubeCoord c j - if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [cubeCoord, TiltedIsing.unitVec]

/-- Incident-face bases stay in one universal lattice enlargement of the box. -/
theorem planarHistory_faceNeighborWindow_subset_box (L U : Fin 3 → ℤ) :
    planarHistory_faceNeighborWindow (planarHistory_cubeBox L U) ⊆
      planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) := by
  intro c hc
  apply (planarHistory_mem_cubeBox _ _ c).mpr
  rcases Finset.mem_union.mp hc with hc | hc
  · have hb := (planarHistory_mem_cubeBox L U c).mp hc
    intro j
    have hj := hb j
    omega
  · obtain ⟨x, hx, hc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    have hb := (planarHistory_mem_cubeBox L U x).mp hx
    intro j
    rw [planarHistory_cubeCoord_sub_unit]
    have hj := hb j
    split_ifs <;> omega

/-- Enlarging the physical coordinate box preserves every original cube. -/
theorem planarHistory_cubeBox_subset_expanded (L U : Fin 3 → ℤ) :
    planarHistory_cubeBox L U ⊆ planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) := by
  intro c hc
  exact planarHistory_faceNeighborWindow_subset_box L U (Finset.mem_union_left _ hc)

/-- The actual outer support sheet projects from the prescribed physical
reference-face window; it cannot contain an additional remote support slot. -/
theorem planarHistory_outerSupportSheet_subset_windowProjection {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (Q : Finset (HexVertex × HexVertex))
    (W : Finset Cube) (hAW : ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, q.1.1 ∈ W) :
    (planarHistory_periodicOuterSupportSheet φ hφ h Q : Set Square) ⊆
      axisPlanePoint 0 '' (W : Set Cube) := by
  intro v hv
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨q.1.1, hAW q (Finset.mem_filter.mp hq).1, rfl⟩

/-- The actual inner support sheet projects from the confined
intermediate face-mask window. -/
theorem planarHistory_innerSupportSheet_subset_windowProjection {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (W : Finset Cube) :
    (planarHistory_periodicInnerSupportSheet h (planarHistory_windowFaceMask h.intermediate W) : Set Square) ⊆
      axisPlanePoint 1 '' (W : Set Cube) := by
  intro v hv
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨q.1.1, ((planarHistory_mem_windowFaceMask _ _ q).mp (Finset.mem_filter.mp hq).1).1, rfl⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryBoxWindows

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_nbhd2_mono`

```lean
theorem planarHistory_nbhd2_mono {A B: Set Square} (hAB: A ⊆ B): nbhd2 A ⊆ nbhd2 B
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_cubeCoord_sub_unit`

```lean
theorem planarHistory_cubeCoord_sub_unit (c: Cube) (i j: Fin 3):
 cubeCoord (c - TiltedIsing.unitVec i) j = cubeCoord c j - if j = i then 1 else 0
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_faceNeighborWindow_subset_box`

```lean
theorem planarHistory_faceNeighborWindow_subset_box (L U: Fin 3 → ℤ):
 planarHistory_faceNeighborWindow (planarHistory_cubeBox L U) ⊆
 planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_cubeBox_subset_expanded`

```lean
theorem planarHistory_cubeBox_subset_expanded (L U: Fin 3 → ℤ):
 planarHistory_cubeBox L U ⊆ planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_outerSupportSheet_subset_windowProjection`

```lean
theorem planarHistory_outerSupportSheet_subset_windowProjection {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (Q: Finset (HexVertex × HexVertex))
 (W: Finset Cube) (hAW: ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, q.1.1 ∈ W):
 (planarHistory_periodicOuterSupportSheet φ hφ h Q: Set Square) ⊆
 axisPlanePoint 0 '' (W: Set Cube)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_innerSupportSheet_subset_windowProjection`

```lean
theorem planarHistory_innerSupportSheet_subset_windowProjection {n Θ₁ Θ₂ : ℕ+}
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (W: Finset Cube):
 (planarHistory_periodicInnerSupportSheet h (planarHistory_windowFaceMask h.intermediate W): Set Square) ⊆
 axisPlanePoint 1 '' (W: Set Cube)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
