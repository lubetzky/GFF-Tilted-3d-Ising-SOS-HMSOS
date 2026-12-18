-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistorySupportEmbedding
public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicSummandTests

/-! # Constructed copying windows for a physical coordinate box

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The one-step physical neighbor window and
transverse copying sheets below are constructed from the confinement box.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Exact coordinate displacement of a positive physical lattice step. -/
theorem planarHistory_cubeCoord_add_unit (x : Cube) (i j : Fin 3) :
    cubeCoord (x + TiltedIsing.unitVec i) j = cubeCoord x j + if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [cubeCoord, TiltedIsing.unitVec]

/-- Both physical neighbors of every cube lie in the universal one-step
coordinate enlargement, with their actual direction labels. -/
theorem planarHistory_cubeBox_neighbors (L U : Fin 3 → ℤ) (i : Fin 3)
    (x : Cube) (hx : x ∈ planarHistory_cubeBox L U) :
    x + TiltedIsing.unitVec i ∈ planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) ∧
    x - TiltedIsing.unitVec i ∈ planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) := by
  have hb := (planarHistory_mem_cubeBox L U x).mp hx
  constructor <;> apply (planarHistory_mem_cubeBox _ _ _).mpr <;> intro j
  · rw [planarHistory_cubeCoord_add_unit]
    have hh := hb j
    split_ifs <;> omega
  · rw [planarHistory_cubeCoord_sub_unit]
    have hh := hb j
    split_ifs <;> omega

/-- The transverse copying sheet contains the complete modification window. -/
theorem planarHistory_cubeBox_mem_sheet (L U : Fin 3 → ℤ) (i : Fin 3) :
    (planarHistory_cubeBox L U : Set Cube) ⊆
      axisPlanePoint i ⁻¹' nbhd2 (axisPlanePoint i '' (planarHistory_cubeBox L U : Set Cube)) := by
  intro x hx
  exact planarHistory_subset_nbhd2 _ (Set.mem_image_of_mem _ hx)

/-- Every transverse adjacent support slot lies in the copying sheet. -/
theorem planarHistory_cubeBox_star_sheet (L U : Fin 3 → ℤ) (i : Fin 3)
    (x : Square) (hx : x ∈ axisPlanePoint i '' (planarHistory_cubeBox L U : Set Cube))
    (y : Square) (hxy : SqStarAdj x y) :
    y ∈ nbhd2 (axisPlanePoint i '' (planarHistory_cubeBox L U : Set Cube)) :=
  planarHistory_related_mem_nbhd2 _ x hx y (Or.inr hxy)

/-- The full actual outer family gets a uniform, history-independent
transverse embedding record from the prescribed coordinate box. -/
def planarHistory_localOuterEmbedding {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (L U : Fin 3 → ℤ)
    (h : SosLocalPlanarHistory φ (planarHistory_cubeBox L U : Set Cube))
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0)
      (axisPlanePoint 0 '' (planarHistory_cubeBox (fun j => L j - 6) (fun j => U j + 6) : Set Cube))) :
    PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 (planarHistory_cubeBox L U : Set Cube) h.OuterDefect
      (fun a => axisDefectSupport 0 a.1.1.1 φ.1) :=
  planarHistory_supportEmbedding 0 L U _
    (fun a => sosSmallLocality_lifted_pair_support_subset φ _ 0 a.1.1
      ⟨φ.1, fun _ _ => rfl⟩) hV

/-- The actual intermediate inner reference gets the same uniform
transverse embedding record, retaining full inner configurations. -/
def planarHistory_localInnerEmbedding {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (L U : Fin 3 → ℤ)
    (h : SosLocalPlanarHistory φ (planarHistory_cubeBox L U : Set Cube))
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1)
      (axisPlanePoint 1 '' (planarHistory_cubeBox (fun j => L j - 6) (fun j => U j + 6) : Set Cube))) :
    PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 (planarHistory_cubeBox L U : Set Cube) h.InnerDefect
      (fun a => axisDefectSupport 1 a.1.1.1 h.intermediate.1) :=
  planarHistory_supportEmbedding 1 L U _
    (fun a => sosSmallLocality_lifted_pair_support_subset φ _ 1 a.1.1 h.intermediate) hV

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryLocalBoxGeometry

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_cubeCoord_add_unit`

```lean
theorem planarHistory_cubeCoord_add_unit (x: Cube) (i j: Fin 3):
 cubeCoord (x + TiltedIsing.unitVec i) j = cubeCoord x j + if j = i then 1 else 0
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_cubeBox_neighbors`

```lean
theorem planarHistory_cubeBox_neighbors (L U: Fin 3 → ℤ) (i: Fin 3)
 (x: Cube) (hx: x ∈ planarHistory_cubeBox L U):
 x + TiltedIsing.unitVec i ∈ planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) ∧
 x - TiltedIsing.unitVec i ∈ planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_cubeBox_mem_sheet`

```lean
theorem planarHistory_cubeBox_mem_sheet (L U: Fin 3 → ℤ) (i: Fin 3):
 (planarHistory_cubeBox L U: Set Cube) ⊆
 axisPlanePoint i ⁻¹' nbhd2 (axisPlanePoint i '' (planarHistory_cubeBox L U: Set Cube))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_cubeBox_star_sheet`

```lean
theorem planarHistory_cubeBox_star_sheet (L U: Fin 3 → ℤ) (i: Fin 3)
 (x: Square) (hx: x ∈ axisPlanePoint i '' (planarHistory_cubeBox L U: Set Cube))
 (y: Square) (hxy: SqStarAdj x y):
 y ∈ nbhd2 (axisPlanePoint i '' (planarHistory_cubeBox L U: Set Cube))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_localOuterEmbedding`

```lean
def planarHistory_localOuterEmbedding {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (L U: Fin 3 → ℤ)
 (h: SosLocalPlanarHistory φ (planarHistory_cubeBox L U: Set Cube))
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 0)
 (axisPlanePoint 0 '' (planarHistory_cubeBox (fun j => L j - 6) (fun j => U j + 6): Set Cube))):
 PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 0 (planarHistory_cubeBox L U: Set Cube) h.OuterDefect
 (fun a => axisDefectSupport 0 a.1.1.1 φ.1)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_localInnerEmbedding`

```lean
def planarHistory_localInnerEmbedding {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (L U: Fin 3 → ℤ)
 (h: SosLocalPlanarHistory φ (planarHistory_cubeBox L U: Set Cube))
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 1)
 (axisPlanePoint 1 '' (planarHistory_cubeBox (fun j => L j - 6) (fun j => U j + 6): Set Cube))):
 PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ 1 (planarHistory_cubeBox L U: Set Cube) h.InnerDefect
 (fun a => axisDefectSupport 1 a.1.1.1 h.intermediate.1)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
