-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarHistoryLift
public import TiltedIsing.Impl.Sos.PlanarHistoryCopyGeometry
public import TiltedIsing.Impl.Sos.PlanarHistoryLocalBoxGeometry
public import TiltedIsing.Impl.Sos.PlanarHistoryBoxEmbedding

/-! # The copying chart of a coordinate box for the planar lift of complete histories

The proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], part 2 (the copy
chart), and the chart of the SOS two-step lift (the proof of Lemma 4.13 [`lem:sos-small-locality`]).
For a coordinate box `(L, U)` of width at most `w` with `w + 14 < c n` on a torus with
`Θ₁, Θ₂ ≥ c n`, the finite sheet `planarHistory_boxWindow L U`, the neighbourhood
`cubeBox (L - 2) (U + 2)` and the transverse charts `nbhd2 (axisPlanePoint j '' sheet)` of the three
axes form an `InterfaceHistoryChart`. The SOS construction `planarHistory_boxCopyGeometry` supplies the
physical chart and the charts of the axes `0, 1`; the vertical axis `2` is the same construction
(`planarHistory_cubeBox_axisEmbedding` for every axis, `planarHistory_nbhd2_projection_box_subset`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Every axis: the transverse neighbourhood of the projected box sheet embeds in the transverse
torus (the confinement embedding of `planarHistory_cubeBox_confinementEmbedding`, for all three axes). -/
theorem interfaceBox_transverseEmbedding (n Θ₁ Θ₂ : ℕ+) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hθ₁ : c * (n : ℝ) ≤ Θ₁) (hθ₂ : c * (n : ℝ)  ≤ Θ₂) (L U : Fin 3 → ℤ) (w : ℝ)
    (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w) (hn : w + 6 < c * (n : ℝ)) (i : Fin 3) :
    Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)
      (nbhd2 (axisPlanePoint i ''
        (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube))) := by
  apply (planarHistory_cubeBox_axisEmbedding n Θ₁ Θ₂ i c hc hc1 hθ₁ hθ₂
    (fun j => (L j - 1) - 2) (fun j => (U j + 1) + 2) (w + 6) ?_ hn).mono
    (planarHistory_nbhd2_projection_box_subset i _ _)
  intro j
  have hh := hw j
  push_cast at hh ⊢
  linarith

/-- **The copying chart of a coordinate box** (the proof of Lemma 4.13 [`lem:sos-small-locality`]; the chart of
`planarHistory_boxCopyGeometry` with the vertical axis added). -/
def interfaceBoxChart (n Θ₁ Θ₂ : ℕ+) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hθ₁ : c * (n : ℝ) ≤ Θ₁) (hθ₂ : c * (n : ℝ) ≤ Θ₂) (L U : Fin 3 → ℤ) (w : ℝ)
    (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w) (hn : w + 14 < c * (n : ℝ)) :
    InterfaceHistoryChart n Θ₁ Θ₂ :=
  let G := planarHistory_boxCopyGeometry n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U w hw hn
  { W := planarHistory_boxWindow L U
    T := G.neighborWindow
    V := fun j => nbhd2 (axisPlanePoint j '' (planarHistory_boxWindow L U : Set Cube))
    sheet_subset := G.window_subset
    inj := G.physical_injective
    neighbors := G.neighbors
    squares := fun j => planarHistory_cubeBox_mem_sheet _ _ j
    star := fun j => planarHistory_cubeBox_star_sheet _ _ j
    transverse_inj := fun j =>
      interfaceBox_transverseEmbedding n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U w hw (by linarith) j }

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceBoxChart`

Source: the proof of Lemma 4.13 [`lem:sos-small-locality`] (the copy chart) used by `lem:interface-perturbed-anchored-lifting` part 2.
Lean: for a torus with `c n ≤ Θ₁, Θ₂`, a coordinate box `(L, U)` of widths at most `w` with
`w + 14 < c n`, the finite sheet `planarHistory_boxWindow L U`, the neighbourhood `cubeBox (L - 2) (U + 2)` and
the transverse charts `nbhd2 (axisPlanePoint j '' sheet)` (all three axes) form an `InterfaceHistoryChart`.
PROVEN; the constants are those of `planarHistory_boxCopyGeometry`.
-/
