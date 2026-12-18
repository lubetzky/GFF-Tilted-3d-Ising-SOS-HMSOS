-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryInnerBoxDots

/-! # Quantitative inner sandwich in the actual second sorting direction

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A cyclic physical-coordinate relabelling applies
the proved outer-cylinder sandwich to the inner reference and its final
ordered state. The actual inner slots and the full reference-dot bounds
are retained, with no new source hypothesis.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Full inner-cylinder confinement by its actual intermediate-reference
normal-dot box. The retained final vertical order supplies the sandwich. -/
theorem planarHistory_innerCylinder_box (τ H : Cube → Bool)
    (hτ : AntitoneIn 1 τ) (hH : AntitoneIn 2 H)
    (D : Finset Square) (P : Set OrientedReferenceFace)
    (hdots : ∀ v ∈ nbhd2 (D : Set Square), ∃ z : ℤ,
      τ (v.1, z, v.2) = true ∧ τ (v.1, z + 1, v.2) = false ∧
        (((v.1, z, v.2), (1 : Fin 3)), true) ∈ P)
    (heq : ∀ c, axisPlanePoint 1 c ∉ (D : Set Square) → H c = τ c)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ P, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (c : Cube) (hc : H c ≠ τ c) :
    ∀ j : Fin 3, L j ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j := by
  let τ' : Cube → Bool := fun c => τ (c.2.2, c.1, c.2.1)
  let H' : Cube → Bool := fun c => H (c.2.2, c.1, c.2.1)
  let D' := D.image (fun v : Square => (v.2, v.1))
  let L' : Fin 3 → ℤ := ![L 1, L 2, L 0]
  let U' : Fin 3 → ℤ := ![U 1, U 2, U 0]
  let P' : Set OrientedReferenceFace :=
    {q | ∀ j : Fin 3, L' j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U' j}
  have hτ' : AntitoneIn 0 τ' := by
    intro c
    have hh := hτ (c.2.2, c.1, c.2.1)
    simpa only [τ', stepCube, setCubeCoord, cubeCoord] using hh
  have hH' : AntitoneIn 1 H' := by
    intro c
    have hh := hH (c.2.2, c.1, c.2.1)
    simpa only [H', stepCube, setCubeCoord, cubeCoord] using hh
  have hdots' : ∀ v ∈ nbhd2 (D' : Set Square), ∃ z : ℤ,
      τ' (z, v.1, v.2) = true ∧ τ' (z + 1, v.1, v.2) = false ∧
        (((z, v.1, v.2), (0 : Fin 3)), true) ∈ P' := by
    intro v hv
    have hv' : (v.2, v.1) ∈ nbhd2 (D : Set Square) :=
      (planarHistory_nbhd2_swap (D : Set Square) v).mp (by
        simpa only [D', Finset.coe_image] using hv)
    obtain ⟨z, ht, hf, hq⟩ := hdots _ hv'
    refine ⟨z, ht, hf, ?_⟩
    intro j
    fin_cases j
    · exact hbox _ hq 1
    · exact hbox _ hq 2
    · exact hbox _ hq 0
  have heq' : ∀ x, axisPlanePoint 0 x ∉ (D' : Set Square) → H' x = τ' x := by
    intro x hx
    apply heq
    intro hm
    apply hx
    exact Finset.mem_image.mpr ⟨(x.2.2, x.2.1), hm, rfl⟩
  have hb := planarHistory_outerCylinder_box τ' H' hτ' hH' D' P' hdots' heq' L' U'
    (fun _ hq => hq) (c.2.1, c.2.2, c.1) hc
  intro j
  fin_cases j
  · exact hb 2
  · exact hb 0
  · exact hb 1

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

### `planarHistory_innerCylinder_box`

```lean
theorem planarHistory_innerCylinder_box (τ H: Cube → Bool)
 (hτ : AntitoneIn 1 τ) (hH: AntitoneIn 2 H)
 (D: Finset Square) (P: Set OrientedReferenceFace)
 (hdots: ∀ v ∈ nbhd2 (D: Set Square), ∃ z: ℤ,
 τ (v.1, z, v.2) = true ∧ τ (v.1, z + 1, v.2) = false ∧
 (((v.1, z, v.2), (1 : Fin 3)), true) ∈ P)
 (heq: ∀ c, axisPlanePoint 1 c ∉ (D: Set Square) → H c = τ c)
 (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ P, ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (c: Cube) (hc: H c ≠ τ c):
 ∀ j: Fin 3, L j ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j
```

-/
