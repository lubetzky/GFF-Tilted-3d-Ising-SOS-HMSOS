-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryBoxEmbedding
public import TiltedIsing.Impl.Sos.PlanarHistoryOrbitRecovery

/-! # Uniform transverse embedding data for actual local history supports

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Three complete transverse neighborhoods
supply all support, wall-endpoint and copying buffers. The record is
derived from one actual coordinate window and is not a counting label.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Every support belongs to its complete radius-two neighborhood. -/
theorem planarHistory_subset_nbhd2 (A : Set Square) : A ⊆ nbhd2 A := by
  intro v hv
  exact mem_nbhd2_of_sqStarDist_le hv (by simp [sqStarDist_eq_supDist])

/-- An adjacent or equal endpoint lies in the full radius-two neighborhood. -/
theorem planarHistory_related_mem_nbhd2 (A : Set Square) (x : Square) (hx : x ∈ A)
    (y : Square) (hxy : x = y ∨ SqStarAdj x y) : y ∈ nbhd2 A := by
  apply mem_nbhd2_of_sqStarDist_le hx
  rcases hxy with rfl | hadj
  · simp [sqStarDist_eq_supDist]
  · rw [sqStarDist_eq_supDist, (sqStarGraph.adj_symm hadj).2]
    norm_num

/-- The three successive neighborhoods of a projected physical box lie
in the projection of its fixed six-step coordinate enlargement. -/
theorem planarHistory_tripleNbhd2_projection_box_subset (i : Fin 3) (L U : Fin 3 → ℤ) :
    nbhd2 (nbhd2 (nbhd2 (axisPlanePoint i '' (planarHistory_cubeBox L U : Set Cube)))) ⊆
      axisPlanePoint i '' (planarHistory_cubeBox (fun j => L j - 6) (fun j => U j + 6) : Set Cube) := by
  have hh := (planarHistory_nbhd2_mono (planarHistory_nbhd2_mono
    (planarHistory_nbhd2_projection_box_subset i L U))).trans
    ((planarHistory_nbhd2_mono (planarHistory_nbhd2_projection_box_subset i
      (fun j => L j - 2) (fun j => U j + 2))).trans
      (planarHistory_nbhd2_projection_box_subset i
        (fun j => (L j - 2) - 2) (fun j => (U j + 2) + 2)))
  have hlo : (fun j => L j - 2 - 2 - 2) = (fun j => L j - 6) := by funext j; ring
  have hhi : (fun j => U j + 2 + 2 + 2) = (fun j => U j + 6) := by funext j; ring
  simpa only [hlo, hhi] using hh

/-- Any full family whose supports lie over the actual modification box
has the exact copying geometry required by the source footprint transports. -/
def planarHistory_supportEmbedding {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (L U : Fin 3 → ℤ) {ι : Type*} (support : ι → Set Square)
    (hs : ∀ d, support d ⊆ axisPlanePoint i '' (planarHistory_cubeBox L U : Set Cube))
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)
      (axisPlanePoint i '' (planarHistory_cubeBox (fun j => L j - 6) (fun j => U j + 6) : Set Cube))) :
    PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ i (planarHistory_cubeBox L U : Set Cube) ι support where
  testWindow := nbhd2 (nbhd2 (axisPlanePoint i '' (planarHistory_cubeBox L U : Set Cube)))
  buffer := nbhd2 (nbhd2 (nbhd2 (axisPlanePoint i '' (planarHistory_cubeBox L U : Set Cube))))
  copy_mem := by
    intro x hx
    exact planarHistory_subset_nbhd2 _ (planarHistory_subset_nbhd2 _
      (planarHistory_subset_nbhd2 _ (Set.mem_image_of_mem _ hx)))
  support_mem := by
    intro d x hx
    exact planarHistory_subset_nbhd2 _ (planarHistory_subset_nbhd2 _
      (planarHistory_subset_nbhd2 _ (hs d hx)))
  neighborhood_mem := fun d x hx => planarHistory_subset_nbhd2 _ (planarHistory_nbhd2_mono (hs d) hx)
  edge_mem := fun d x hx y hxy => planarHistory_related_mem_nbhd2 _ x
    (planarHistory_nbhd2_mono (hs d) hx) y hxy
  buffer_mem := fun x hx y hxy => mem_nbhd2_of_sqStarDist_le hx
    (by simpa only [sqStarDist, SimpleGraph.dist_comm] using hxy)
  injective := hV.mono (planarHistory_tripleNbhd2_projection_box_subset i L U)

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistorySupportEmbedding

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_subset_nbhd2`

```lean
theorem planarHistory_subset_nbhd2 (A: Set Square): A ⊆ nbhd2 A
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_related_mem_nbhd2`

```lean
theorem planarHistory_related_mem_nbhd2 (A: Set Square) (x: Square) (hx: x ∈ A)
 (y: Square) (hxy: x = y ∨ SqStarAdj x y): y ∈ nbhd2 A
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_tripleNbhd2_projection_box_subset`

```lean
theorem planarHistory_tripleNbhd2_projection_box_subset (i: Fin 3) (L U: Fin 3 → ℤ):
 nbhd2 (nbhd2 (nbhd2 (axisPlanePoint i '' (planarHistory_cubeBox L U: Set Cube)))) ⊆
 axisPlanePoint i '' (planarHistory_cubeBox (fun j => L j - 6) (fun j => U j + 6): Set Cube)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_supportEmbedding`

```lean
def planarHistory_supportEmbedding {n Θ₁ Θ₂ : ℕ+} (i: Fin 3)
 (L U: Fin 3 → ℤ) {ι : Type*} (support: ι → Set Square)
 (hs: ∀ d, support d ⊆ axisPlanePoint i '' (planarHistory_cubeBox L U: Set Cube))
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i)
 (axisPlanePoint i '' (planarHistory_cubeBox (fun j => L j - 6) (fun j => U j + 6): Set Cube))):
 PlanarHistoryFootprintEmbedding n Θ₁ Θ₂ i (planarHistory_cubeBox L U: Set Cube) ι support where
 testWindow
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
