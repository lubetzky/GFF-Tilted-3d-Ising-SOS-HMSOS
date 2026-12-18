-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryBoxSandwich

/-! # Actual inner reference dots and transverse-coordinate interchange

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The inner sorting direction uses its own
reference normal dots. Interchanging transverse coordinates preserves
the full radius-two neighborhood, without a coordinate cutoff.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Every transverse square has its actual positive reference normal dot,
whose transition identifies the complete sorted reference fiber. -/
theorem planarHistory_axisOneDot (τ : Cube → Bool)
    (hends : HasFiberEnds 1 τ) (hmono : AntitoneIn 1 τ)
    (D : Set Square) (P : Set OrientedReferenceFace)
    (hP : axisReferenceFootprint 1 τ (nbhd2 D) ⊆ P)
    (v : Square) (hv : v ∈ nbhd2 D) :
    ∃ z : ℤ, τ (v.1, z, v.2) = true ∧ τ (v.1, z + 1, v.2) = false ∧
      (((v.1, z, v.2), (1 : Fin 3)), true) ∈ P := by
  let base : Cube := (v.1, 0, v.2)
  let ω := fiber 1 τ base
  have hω : ω = sorted ω := sorted_unique ω (hends base) ω (hends base)
    (planarHistory_antitone_line τ 1 hmono base) rfl
  let z := charge ω - 1
  have ht : τ (v.1, z, v.2) = true := by
    have he := congrFun hω z
    simpa [ω, fiber, base, setCubeCoord, z, sorted] using he
  have hf : τ (v.1, z + 1, v.2) = false := by
    have he := congrFun hω (charge ω)
    simpa [ω, fiber, base, setCubeCoord, z, sorted] using he
  refine ⟨z, ht, hf, hP ?_⟩
  refine ⟨⟨?_, ht⟩, hv, ?_⟩
  · change τ (v.1, z, v.2) ≠ τ ((v.1, z, v.2) + TiltedIsing.unitVec 1)
    have he : (v.1, z, v.2) + TiltedIsing.unitVec 1 = (v.1, z + 1, v.2) := by
      simp [TiltedIsing.unitVec]
    rw [he, ht, hf]; decide
  · simpa [axisPlanePoint, TiltedIsing.unitVec] using hv

/-- Interchanging both transverse coordinates preserves every radius-two
support neighborhood exactly. -/
theorem planarHistory_nbhd2_swap (D : Set Square) (v : Square) :
    v ∈ nbhd2 ((fun w : Square => (w.2, w.1)) '' D) ↔ (v.2, v.1) ∈ nbhd2 D := by
  constructor
  · intro hv
    obtain ⟨_, ⟨w, hw, rfl⟩, hd⟩ := mem_nbhd2_exists hv
    apply mem_nbhd2_of_sqStarDist_le hw
    simpa only [sqStarDist_eq_supDist, Prod.fst, Prod.snd, max_comm] using hd
  · intro hv
    obtain ⟨w, hw, hd⟩ := mem_nbhd2_exists hv
    apply mem_nbhd2_of_sqStarDist_le (Set.mem_image_of_mem (fun w : Square => (w.2, w.1)) hw)
    simpa only [sqStarDist_eq_supDist, Prod.fst, Prod.snd, max_comm] using hd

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

### `planarHistory_axisOneDot`

```lean
theorem planarHistory_axisOneDot (τ : Cube → Bool)
 (hends: HasFiberEnds 1 τ) (hmono: AntitoneIn 1 τ)
 (D: Set Square) (P: Set OrientedReferenceFace)
 (hP: axisReferenceFootprint 1 τ (nbhd2 D) ⊆ P)
 (v: Square) (hv: v ∈ nbhd2 D):
 ∃ z: ℤ, τ (v.1, z, v.2) = true ∧ τ (v.1, z + 1, v.2) = false ∧
 (((v.1, z, v.2), (1 : Fin 3)), true) ∈ P
```

### `planarHistory_nbhd2_swap`

```lean
theorem planarHistory_nbhd2_swap (D: Set Square) (v: Square):
 v ∈ nbhd2 ((fun w: Square => (w.2, w.1)) '' D) ↔ (v.2, v.1) ∈ nbhd2 D
```

-/
