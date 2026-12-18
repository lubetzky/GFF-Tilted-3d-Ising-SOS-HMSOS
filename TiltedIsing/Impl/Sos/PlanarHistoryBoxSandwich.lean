-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryBoxDots
public import TiltedIsing.Impl.Sos.PlanarHistoryReferencePatches

/-! # Quantitative physical-coordinate outer sandwich

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The actual ordered intermediate is bracketed
by unchanged fibers just outside the finite full support. Their normal
dots belong to the prescribed footprint, so its coordinate bounds also
bound every changed cube, independently of the reference transition heights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The literal reference-dot transition bounds any occupied point on
its sorted physical fiber from above, and any unoccupied point from below. -/
theorem planarHistory_axisZeroDot_transition (τ : Cube → Bool) (hτ : AntitoneIn 0 τ)
    (v : Square) (z : ℤ) (ht : τ (z, v.1, v.2) = true)
    (hf : τ (z + 1, v.1, v.2) = false) (x : ℤ) :
    (τ (x, v.1, v.2) = true → x ≤ z) ∧
      (τ (x, v.1, v.2) = false → z < x) := by
  have ho := planarHistory_antitone_line τ 0 hτ (0, v.1, v.2)
  have ho' : Antitone (fun x : ℤ => τ (x, v.1, v.2)) := ho
  constructor
  · intro hx
    by_contra hn
    have hs := ho' (show z + 1 ≤ x by omega)
    dsimp only at hs
    rw [hx, hf] at hs
    exact Bool.noConfusion (Bool.le_iff_imp.mp hs rfl)
  · intro hx
    by_contra hn
    have hs := ho' (show x ≤ z by omega)
    dsimp only at hs
    rw [ht, hx] at hs
    exact Bool.noConfusion (Bool.le_iff_imp.mp hs rfl)

/-- Full outer-cylinder confinement by the coordinate box of its actual
reference footprint. The proof uses the actual intermediate's retained
order and the two unchanged neighboring fibers, without an energy bound. -/
theorem planarHistory_outerCylinder_box (τ H : Cube → Bool)
    (hτ : AntitoneIn 0 τ) (hH : AntitoneIn 1 H)
    (D : Finset Square) (P : Set OrientedReferenceFace)
    (hdots : ∀ v ∈ nbhd2 (D : Set Square), ∃ z : ℤ,
      τ (z, v.1, v.2) = true ∧ τ (z + 1, v.1, v.2) = false ∧
        (((z, v.1, v.2), (0 : Fin 3)), true) ∈ P)
    (heq : ∀ c, axisPlanePoint 0 c ∉ (D : Set Square) → H c = τ c)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ P, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (c : Cube) (hc : H c ≠ τ c) :
    ∀ j : Fin 3, L j ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j := by
  have hcD : (c.2.1, c.2.2) ∈ D := by
    by_contra hn
    exact hc (heq c hn)
  obtain ⟨l, r, hlc, hcr, hlD, hrD, hlnot, hrnot⟩ := planarHistory_lineExtrema hcD
  have hv : (c.2.1, c.2.2) ∈ nbhd2 (D : Set Square) :=
    mem_nbhd2_of_sqStarDist_le hcD (by simp [sqStarDist_eq_supDist])
  have hvl : (l - 1, c.2.2) ∈ nbhd2 (D : Set Square) :=
    mem_nbhd2_of_sqStarDist_le hlD (by simp [sqStarDist_eq_supDist])
  have hvr : (r + 1, c.2.2) ∈ nbhd2 (D : Set Square) :=
    mem_nbhd2_of_sqStarDist_le hrD (by simp [sqStarDist_eq_supDist])
  obtain ⟨z, hzt, hzf, hzP⟩ := hdots _ hv
  obtain ⟨zl, hzlt, hzlf, hzlP⟩ := hdots _ hvl
  obtain ⟨zr, hzrt, hzrf, hzrP⟩ := hdots _ hvr
  have hline := planarHistory_antitone_line H 1 hH c
  have hleft : H c ≤ τ (c.1, l - 1, c.2.2) := by
    have hs := hline (show l - 1 ≤ c.2.1 by omega)
    change H (c.1, c.2.1, c.2.2) ≤ H (c.1, l - 1, c.2.2) at hs
    rw [heq (c.1, l - 1, c.2.2) hlnot] at hs
    exact hs
  have hright : τ (c.1, r + 1, c.2.2) ≤ H c := by
    have hs := hline (show c.2.1 ≤ r + 1 by omega)
    change H (c.1, r + 1, c.2.2) ≤ H (c.1, c.2.1, c.2.2) at hs
    rw [heq (c.1, r + 1, c.2.2) hrnot] at hs
    exact hs
  have h0 : L 0 ≤ c.1 ∧ c.1 ≤ U 0 := by
    have hb := hbox _ hzP 0
    have hbl := hbox _ hzlP 0
    have hbr := hbox _ hzrP 0
    change L 0 ≤ z ∧ z ≤ U 0 at hb
    change L 0 ≤ zl ∧ zl ≤ U 0 at hbl
    change L 0 ≤ zr ∧ zr ≤ U 0 at hbr
    cases htc : τ c with
    | false =>
      have hHc : H c = true := by cases he : H c <;> simp_all
      have hlt : τ (c.1, l - 1, c.2.2) = true := Bool.le_iff_imp.mp hleft hHc
      have hlbound := (planarHistory_axisZeroDot_transition τ hτ (l - 1, c.2.2) zl hzlt hzlf c.1).1 hlt
      have hbound := (planarHistory_axisZeroDot_transition τ hτ (c.2.1, c.2.2) z hzt hzf c.1).2 htc
      omega
    | true =>
      have hHc : H c = false := by cases he : H c <;> simp_all
      have hrf : τ (c.1, r + 1, c.2.2) = false := by
        cases he : τ (c.1, r + 1, c.2.2)
        · rfl
        · rw [he, hHc] at hright
          exact Bool.noConfusion (Bool.le_iff_imp.mp hright rfl)
      have hrbound := (planarHistory_axisZeroDot_transition τ hτ (r + 1, c.2.2) zr hzrt hzrf c.1).2 hrf
      have hbound := (planarHistory_axisZeroDot_transition τ hτ (c.2.1, c.2.2) z hzt hzf c.1).1 htc
      omega
  intro j
  fin_cases j
  · exact h0
  · exact hbox _ hzP 1
  · exact hbox _ hzP 2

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

### `planarHistory_axisZeroDot_transition`

```lean
theorem planarHistory_axisZeroDot_transition (τ : Cube → Bool) (hτ : AntitoneIn 0 τ)
 (v: Square) (z: ℤ) (ht: τ (z, v.1, v.2) = true)
 (hf: τ (z + 1, v.1, v.2) = false) (x: ℤ):
 (τ (x, v.1, v.2) = true → x ≤ z) ∧
 (τ (x, v.1, v.2) = false → z < x)
```

### `planarHistory_outerCylinder_box`

```lean
theorem planarHistory_outerCylinder_box (τ H: Cube → Bool)
 (hτ : AntitoneIn 0 τ) (hH: AntitoneIn 1 H)
 (D: Finset Square) (P: Set OrientedReferenceFace)
 (hdots: ∀ v ∈ nbhd2 (D: Set Square), ∃ z: ℤ,
 τ (z, v.1, v.2) = true ∧ τ (z + 1, v.1, v.2) = false ∧
 (((z, v.1, v.2), (0 : Fin 3)), true) ∈ P)
 (heq: ∀ c, axisPlanePoint 0 c ∉ (D: Set Square) → H c = τ c)
 (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ P, ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (c: Cube) (hc: H c ≠ τ c):
 ∀ j: Fin 3, L j ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j
```

-/
