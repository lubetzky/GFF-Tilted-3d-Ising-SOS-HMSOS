-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryLiftGeometry

/-! # The actual finite physical reference-face bounding box

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The box is defined by the
coordinate extrema of the full physical reference-face mask. Its width
is controlled by actual pairwise coordinate distance, so the constants
are independent of the chosen reference, window and history realization.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- All actual base coordinates in one direction of a finite physical face mask. -/
def planarHistory_faceCoordinateValues (A : Finset OrientedReferenceFace) (j : Fin 3) : Finset ℤ :=
  A.image (fun q => cubeCoord q.1.1 j)

/-- The literal lower coordinate boundary of the physical pattern lift. -/
def planarHistory_faceBoxLower (A : Finset OrientedReferenceFace) (hA : A.Nonempty) (j : Fin 3) : ℤ :=
  (planarHistory_faceCoordinateValues A j).min' (hA.image _)

/-- The literal upper coordinate boundary of the physical pattern lift. -/
def planarHistory_faceBoxUpper (A : Finset OrientedReferenceFace) (hA : A.Nonempty) (j : Fin 3) : ℤ :=
  (planarHistory_faceCoordinateValues A j).max' (hA.image _)

/-- Every prescribed reference face lies in its actual coordinate bounding box. -/
theorem planarHistory_faceBox_bounds (A : Finset OrientedReferenceFace) (hA : A.Nonempty)
    (q : OrientedReferenceFace) (hq : q ∈ A) (j : Fin 3) :
    planarHistory_faceBoxLower A hA j ≤ cubeCoord q.1.1 j ∧
      cubeCoord q.1.1 j ≤ planarHistory_faceBoxUpper A hA j := by
  have hm : cubeCoord q.1.1 j ∈ planarHistory_faceCoordinateValues A j := Finset.mem_image.mpr ⟨q, hq, rfl⟩
  exact ⟨Finset.min'_le _ _ hm, Finset.le_max' _ _ hm⟩

/-- Pairwise coordinate control bounds the exact coordinate-box width. -/
theorem planarHistory_faceBox_width (A : Finset OrientedReferenceFace) (hA : A.Nonempty)
    (w : ℝ) (hw : ∀ q ∈ A, ∀ r ∈ A, ∀ j : Fin 3,
      |(cubeCoord q.1.1 j : ℝ) - (cubeCoord r.1.1 j : ℝ)| ≤ w) (j : Fin 3) :
    ((planarHistory_faceBoxUpper A hA j - planarHistory_faceBoxLower A hA j : ℤ) : ℝ) ≤ w := by
  have hlo := Finset.min'_mem (planarHistory_faceCoordinateValues A j) (hA.image _)
  have hhi := Finset.max'_mem (planarHistory_faceCoordinateValues A j) (hA.image _)
  obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hlo
  obtain ⟨r, hr, her⟩ := Finset.mem_image.mp hhi
  change cubeCoord q.1.1 j = planarHistory_faceBoxLower A hA j at heq
  change cubeCoord r.1.1 j = planarHistory_faceBoxUpper A hA j at her
  have hh := (le_abs_self ((cubeCoord r.1.1 j : ℝ) - (cubeCoord q.1.1 j : ℝ))).trans (hw r hr q hq j)
  simpa only [her, heq, Int.cast_sub] using hh

/-- Square-star distance controls both exact integer transverse coordinates. -/
theorem planarHistory_sqStarDist_coordinate_bounds (x y : Square) (r : ℕ)
    (hr : sqStarDist x y ≤ r) : |x.1 - y.1| ≤ (r : ℤ) ∧ |x.2 - y.2| ≤ (r : ℤ) := by
  rw [sqStarDist_eq_supDist] at hr
  have h₁ : (Int.natAbs (x.1 - y.1) : ℤ) ≤ (r : ℤ) := by
    exact_mod_cast (le_trans (le_max_left _ _) hr)
  have h₂ : (Int.natAbs (x.2 - y.2) : ℤ) ≤ (r : ℤ) := by
    exact_mod_cast (le_trans (le_max_right _ _) hr)
  exact ⟨by simpa only [Int.natCast_natAbs] using h₁, by simpa only [Int.natCast_natAbs] using h₂⟩

/-- A complete radius-two transverse neighborhood of a coordinate box
projects from its fixed two-step physical enlargement. -/
theorem planarHistory_nbhd2_projection_box_subset (i : Fin 3) (L U : Fin 3 → ℤ) :
    nbhd2 (axisPlanePoint i '' (planarHistory_cubeBox L U : Set Cube)) ⊆
      axisPlanePoint i '' (planarHistory_cubeBox (fun j => L j - 2) (fun j => U j + 2) : Set Cube) := by
  intro v hv
  obtain ⟨w, ⟨c, hc, rfl⟩, hd⟩ := mem_nbhd2_exists hv
  have hb := (planarHistory_mem_cubeBox L U c).mp hc
  have hd' := planarHistory_sqStarDist_coordinate_bounds v (axisPlanePoint i c) 2 hd
  let x := setCubeCoord (axisSortingFiberBase i v) i (cubeCoord c i)
  refine ⟨x, (planarHistory_mem_cubeBox _ _ x).mpr ?_, ?_⟩
  · have h₀ := hb 0
    have h₁ := hb 1
    have h₂ := hb 2
    have hd₁ := abs_le.mp hd'.1
    have hd₂ := abs_le.mp hd'.2
    intro j
    fin_cases i <;> fin_cases j <;>
      norm_num [x, axisSortingFiberBase, setCubeCoord, cubeCoord, axisPlanePoint] at * <;> omega
  · fin_cases i <;> rfl

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryFaceBox

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_faceCoordinateValues`

```lean
def planarHistory_faceCoordinateValues (A: Finset OrientedReferenceFace) (j: Fin 3): Finset ℤ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_faceBoxLower`

```lean
def planarHistory_faceBoxLower (A: Finset OrientedReferenceFace) (hA: A.Nonempty) (j: Fin 3): ℤ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_faceBoxUpper`

```lean
def planarHistory_faceBoxUpper (A: Finset OrientedReferenceFace) (hA: A.Nonempty) (j: Fin 3): ℤ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_faceBox_bounds`

```lean
theorem planarHistory_faceBox_bounds (A: Finset OrientedReferenceFace) (hA: A.Nonempty)
 (q: OrientedReferenceFace) (hq: q ∈ A) (j: Fin 3):
 planarHistory_faceBoxLower A hA j ≤ cubeCoord q.1.1 j ∧
 cubeCoord q.1.1 j ≤ planarHistory_faceBoxUpper A hA j
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_faceBox_width`

```lean
theorem planarHistory_faceBox_width (A: Finset OrientedReferenceFace) (hA: A.Nonempty)
 (w: ℝ) (hw: ∀ q ∈ A, ∀ r ∈ A, ∀ j: Fin 3,
 |(cubeCoord q.1.1 j: ℝ) - (cubeCoord r.1.1 j: ℝ)| ≤ w) (j: Fin 3):
 ((planarHistory_faceBoxUpper A hA j - planarHistory_faceBoxLower A hA j: ℤ): ℝ) ≤ w
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sqStarDist_coordinate_bounds`

```lean
theorem planarHistory_sqStarDist_coordinate_bounds (x y: Square) (r: ℕ)
 (hr: sqStarDist x y ≤ r): |x.1 - y.1| ≤ (r: ℤ) ∧ |x.2 - y.2| ≤ (r: ℤ)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_nbhd2_projection_box_subset`

```lean
theorem planarHistory_nbhd2_projection_box_subset (i: Fin 3) (L U: Fin 3 → ℤ):
 nbhd2 (axisPlanePoint i '' (planarHistory_cubeBox L U: Set Cube)) ⊆
 axisPlanePoint i '' (planarHistory_cubeBox (fun j => L j - 2) (fun j => U j + 2): Set Cube)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
