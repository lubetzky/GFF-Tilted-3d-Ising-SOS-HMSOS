-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryLocalBoxGeometry

/-! # Uniform coordinate copying charts derived widths

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Every fixed coordinate enlargement has
its exact additive width cost; a single fourteen-step margin supplies
all physical, transverse and full-family footprint copying charts.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Exact additive coordinate-width cost of a fixed lattice margin. -/
theorem planarHistory_cubeBox_expanded_width (L U : Fin 3 → ℤ) (w : ℝ)
    (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w) (m : ℤ) :
    ∀ j, (((U j + m) - (L j - m) : ℤ) : ℝ) ≤ w + 2 * m := by
  intro j
  have hh := hw j
  push_cast at hh ⊢
  linarith

/-- Larger coordinate margins contain every smaller complete window. -/
theorem planarHistory_cubeBox_margin_mono (L U : Fin 3 → ℤ) (m k : ℤ) (hmk : m ≤ k) :
    planarHistory_cubeBox (fun j => L j - m) (fun j => U j + m) ⊆
      planarHistory_cubeBox (fun j => L j - k) (fun j => U j + k) := by
  intro x hx
  have hb := (planarHistory_mem_cubeBox _ _ x).mp hx
  apply (planarHistory_mem_cubeBox _ _ x).mpr
  intro j
  have hh := hb j
  omega

/-- One width bound gives the actual physical and transverse copying
embeddings and the larger full-footprint buffers in all sorting directions. -/
theorem planarHistory_coordinate_embeddings (n Θ₁ Θ₂ : ℕ+)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n : ℝ) ≤ Θ₁)
    (hθ₂ : c * (n : ℝ) ≤ Θ₂) (L U : Fin 3 → ℤ) (w : ℝ)
    (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w) (hn : w + 14 < c * (n : ℝ)) :
    Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (planarHistory_cubeBox (fun j => L j - 2) (fun j => U j + 2) : Set Cube) ∧
    (∀ i : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (i.castAdd 1))
      (nbhd2 (axisPlanePoint (i.castAdd 1) ''
        (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube)))) ∧
    ∀ i : Fin 3, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)
      (axisPlanePoint i '' (planarHistory_cubeBox (fun j => (L j - 1) - 6)
        (fun j => (U j + 1) + 6) : Set Cube)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hcn : c * (n : ℝ) ≤ (n : ℝ) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · exact planarHistory_cubeBox_physicalEmbedding n Θ₁ Θ₂ _ _ (w+4)
      (by intro j; have hh := hw j; push_cast at hh ⊢; linarith) (by linarith)
  · exact planarHistory_cubeBox_confinementEmbedding n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ L U w hw (by linarith)
  · intro i
    apply planarHistory_cubeBox_axisEmbedding n Θ₁ Θ₂ i c hc hc1 hθ₁ hθ₂ _ _ (w+14) ?_ hn
    intro j
    have hh := hw j
    push_cast at hh ⊢
    linarith

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCoordinateEmbedding

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_cubeBox_expanded_width`

```lean
theorem planarHistory_cubeBox_expanded_width (L U: Fin 3 → ℤ) (w: ℝ)
 (hw: ∀ j, ((U j - L j: ℤ): ℝ) ≤ w) (m: ℤ):
 ∀ j, (((U j + m) - (L j - m): ℤ): ℝ) ≤ w + 2 * m
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_cubeBox_margin_mono`

```lean
theorem planarHistory_cubeBox_margin_mono (L U: Fin 3 → ℤ) (m k: ℤ) (hmk: m ≤ k):
 planarHistory_cubeBox (fun j => L j - m) (fun j => U j + m) ⊆
 planarHistory_cubeBox (fun j => L j - k) (fun j => U j + k)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_coordinate_embeddings`

```lean
theorem planarHistory_coordinate_embeddings (n Θ₁ Θ₂ : ℕ+)
 (c: ℝ) (hc: 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n: ℝ) ≤ Θ₁)
 (hθ₂ : c * (n: ℝ) ≤ Θ₂) (L U: Fin 3 → ℤ) (w: ℝ)
 (hw: ∀ j, ((U j - L j: ℤ): ℝ) ≤ w) (hn: w + 14 < c * (n: ℝ)):
 Set.InjOn (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (planarHistory_cubeBox (fun j => L j - 2) (fun j => U j + 2): Set Cube) ∧
 (∀ i: Fin 2, Set.InjOn
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ (i.castAdd 1))
 (nbhd2 (axisPlanePoint (i.castAdd 1) ''
 (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1): Set Cube)))) ∧
 ∀ i: Fin 3, Set.InjOn
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i)
 (axisPlanePoint i '' (planarHistory_cubeBox (fun j => (L j - 1) - 6)
 (fun j => (U j + 1) + 6): Set Cube))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
