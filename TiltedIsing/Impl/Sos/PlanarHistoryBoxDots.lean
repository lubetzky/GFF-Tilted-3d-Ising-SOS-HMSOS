-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryConfinement

/-! # Reference-dot bounds for the quantitative outer sandwich

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A normal dot fixes the complete sorted reference
fiber. Finite support line extrema locate unchanged boundary fibers one
step outside the full transverse support, retaining their actual dots.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The first and last occupied transverse squares locate unchanged
neighboring fibers on each finite support line. -/
theorem planarHistory_lineExtrema {D : Finset Square} {v : Square} (hv : v ∈ D) :
    ∃ l r : ℤ, l ≤ v.1 ∧ v.1 ≤ r ∧ (l, v.2) ∈ D ∧ (r, v.2) ∈ D ∧
      (l - 1, v.2) ∉ D ∧ (r + 1, v.2) ∉ D := by
  let L := (D.filter fun x => x.2 = v.2).image fun x => x.1
  have hvL : v.1 ∈ L := Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩, rfl⟩
  have hL : L.Nonempty := ⟨v.1, hvL⟩
  let l := L.min' hL
  let r := L.max' hL
  have hlmem : l ∈ L := Finset.min'_mem _ _
  have hrmem : r ∈ L := Finset.max'_mem _ _
  rcases Finset.mem_image.mp hlmem with ⟨wl, hwl, hwlx⟩
  rcases Finset.mem_image.mp hrmem with ⟨wr, hwr, hwrx⟩
  have hwlD : wl ∈ D := (Finset.mem_filter.mp hwl).1
  have hwlY : wl.2 = v.2 := (Finset.mem_filter.mp hwl).2
  have hwrD : wr ∈ D := (Finset.mem_filter.mp hwr).1
  have hwrY : wr.2 = v.2 := (Finset.mem_filter.mp hwr).2
  have hwlX : wl.1 = l := hwlx
  have hwrX : wr.1 = r := hwrx
  have hmin : l ≤ v.1 := Finset.min'_le _ _ hvL
  have hmax : v.1 ≤ r := Finset.le_max' _ _ hvL
  have hlnot : (l - 1, v.2) ∉ D := by
    intro hbad
    have hmem : l - 1 ∈ L := Finset.mem_image.mpr
      ⟨(l - 1, v.2), Finset.mem_filter.mpr ⟨hbad, rfl⟩, rfl⟩
    have h := Finset.min'_le _ _ hmem
    omega
  have hrnot : (r + 1, v.2) ∉ D := by
    intro hbad
    have hmem : r + 1 ∈ L := Finset.mem_image.mpr
      ⟨(r + 1, v.2), Finset.mem_filter.mpr ⟨hbad, rfl⟩, rfl⟩
    have h := Finset.le_max' _ _ hmem
    omega
  refine ⟨l, r, hmin, hmax, ?_, ?_, hlnot, hrnot⟩
  · have : (wl.1, wl.2) = (l, v.2) := Prod.ext hwlX hwlY
    rw [← this]
    exact hwlD
  · have : (wr.1, wr.2) = (r, v.2) := Prod.ext hwrX hwrY
    rw [← this]
    exact hwrD

/-- Every transverse square has its actual positive reference normal dot,
whose transition identifies the complete sorted reference fiber. -/
theorem planarHistory_axisZeroDot (τ : Cube → Bool)
    (hends : HasFiberEnds 0 τ) (hmono : AntitoneIn 0 τ)
    (D : Set Square) (P : Set OrientedReferenceFace)
    (hP : axisReferenceFootprint 0 τ (nbhd2 D) ⊆ P)
    (v : Square) (hv : v ∈ nbhd2 D) :
    ∃ z : ℤ, τ (z, v.1, v.2) = true ∧ τ (z + 1, v.1, v.2) = false ∧
      (((z, v.1, v.2), (0 : Fin 3)), true) ∈ P := by
  let base : Cube := (0, v.1, v.2)
  let ω := fiber 0 τ base
  have hω : ω = sorted ω := sorted_unique ω (hends base) ω (hends base)
    (planarHistory_antitone_line τ 0 hmono base) rfl
  let z := charge ω - 1
  have ht : τ (z, v.1, v.2) = true := by
    have he := congrFun hω z
    simpa [ω, fiber, base, setCubeCoord, z, sorted] using he
  have hf : τ (z + 1, v.1, v.2) = false := by
    have he := congrFun hω (charge ω)
    simpa [ω, fiber, base, setCubeCoord, z, sorted] using he
  refine ⟨z, ht, hf, hP ?_⟩
  refine ⟨⟨?_, ht⟩, hv, ?_⟩
  · change τ (z, v.1, v.2) ≠ τ ((z, v.1, v.2) + TiltedIsing.unitVec 0)
    have he : (z, v.1, v.2) + TiltedIsing.unitVec 0 = (z + 1, v.1, v.2) := by
      simp [TiltedIsing.unitVec]
    rw [he, ht, hf]; decide
  · simpa [axisPlanePoint, TiltedIsing.unitVec] using hv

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

### `planarHistory_lineExtrema`

```lean
theorem planarHistory_lineExtrema {D: Finset Square} {v: Square} (hv: v ∈ D):
 ∃ l r: ℤ, l ≤ v.1 ∧ v.1 ≤ r ∧ (l, v.2) ∈ D ∧ (r, v.2) ∈ D ∧
 (l - 1, v.2) ∉ D ∧ (r + 1, v.2) ∉ D
```

### `planarHistory_axisZeroDot`

```lean
theorem planarHistory_axisZeroDot (τ : Cube → Bool)
 (hends: HasFiberEnds 0 τ) (hmono: AntitoneIn 0 τ)
 (D: Set Square) (P: Set OrientedReferenceFace)
 (hP: axisReferenceFootprint 0 τ (nbhd2 D) ⊆ P)
 (v: Square) (hv: v ∈ nbhd2 D):
 ∃ z: ℤ, τ (z, v.1, v.2) = true ∧ τ (z + 1, v.1, v.2) = false ∧
 (((z, v.1, v.2), (0 : Fin 3)), true) ∈ P
```

-/
