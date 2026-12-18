-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryFaceBox

/-! # Uniform embedding of the actual coordinate confinement box

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Width bounds apply to all three physical
coordinates and therefore to every sorting direction, retaining the
actual tilted period offsets.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Coordinate widths bound every pair of points of the complete box. -/
theorem planarHistory_cubeBox_coordinate_width (L U : Fin 3 → ℤ) (w : ℝ)
    (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w)
    (x y : Cube) (hx : x ∈ planarHistory_cubeBox L U)
    (hy : y ∈ planarHistory_cubeBox L U) (j : Fin 3) :
    |(cubeCoord x j : ℝ) - (cubeCoord y j : ℝ)| ≤ w := by
  have hxb := (planarHistory_mem_cubeBox L U x).mp hx j
  have hyb := (planarHistory_mem_cubeBox L U y).mp hy j
  have hlx : (L j : ℝ) ≤ cubeCoord x j := by exact_mod_cast hxb.1
  have hux : (cubeCoord x j : ℝ) ≤ U j := by exact_mod_cast hxb.2
  have hly : (L j : ℝ) ≤ cubeCoord y j := by exact_mod_cast hyb.1
  have huy : (cubeCoord y j : ℝ) ≤ U j := by exact_mod_cast hyb.2
  have hwj := hw j
  push_cast at hwj
  rw [abs_le]
  constructor <;> linarith

/-- Each transverse projection inherits the same coordinate width. -/
theorem planarHistory_cubeBox_projection_width (i : Fin 3) (L U : Fin 3 → ℤ) (w : ℝ)
    (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w)
    (x y : Square) (hx : x ∈ axisPlanePoint i '' (planarHistory_cubeBox L U : Set Cube))
    (hy : y ∈ axisPlanePoint i '' (planarHistory_cubeBox L U : Set Cube)) :
    max |(x.1 : ℝ) - (y.1 : ℝ)| |(x.2 : ℝ) - (y.2 : ℝ)| ≤ w := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have h₀ := planarHistory_cubeBox_coordinate_width L U w hw a b ha hb 0
  have h₁ := planarHistory_cubeBox_coordinate_width L U w hw a b ha hb 1
  have h₂ := planarHistory_cubeBox_coordinate_width L U w hw a b ha hb 2
  fin_cases i <;> simp only [axisPlanePoint, cubeCoord] at * <;> exact max_le (by assumption) (by assumption)

/-- Every sorting quotient embeds a sufficiently narrow actual box. -/
theorem planarHistory_cubeBox_axisEmbedding (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n : ℝ) ≤ Θ₁)
    (hθ₂ : c * (n : ℝ) ≤ Θ₂) (L U : Fin 3 → ℤ) (w : ℝ)
    (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w) (hn : w < c * (n : ℝ)) :
    Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)
      (axisPlanePoint i '' (planarHistory_cubeBox L U : Set Cube)) := by
  apply planarHistory_axisQuotient_injOn_of_width n Θ₁ Θ₂ i c
    (fun _ => planarHistory_axisPeriod_lower_bound n Θ₁ Θ₂ i c hc hc1 hθ₁ hθ₂)
  intro x hx y hy
  exact (planarHistory_cubeBox_projection_width i L U w hw x y hx hy).trans_lt hn

/-- The actual physical quotient embeds a narrow coordinate box. -/
theorem planarHistory_cubeBox_physicalEmbedding (n Θ₁ Θ₂ : ℕ+) (L U : Fin 3 → ℤ)
    (w : ℝ) (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w) (hn : w < (n : ℝ)) :
    Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (planarHistory_cubeBox L U : Set Cube) := by
  apply planarHistory_physicalQuotient_injOn_of_coordinate_width
  intro x hx y hy j
  exact (planarHistory_cubeBox_coordinate_width L U w hw x y hx hy j).trans_lt hn

/-- A single six-step margin embeds both transverse neighborhoods required
by the actual two-stage confinement theorem. -/
theorem planarHistory_cubeBox_confinementEmbedding (n Θ₁ Θ₂ : ℕ+)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n : ℝ) ≤ Θ₁)
    (hθ₂ : c * (n : ℝ) ≤ Θ₂) (L U : Fin 3 → ℤ) (w : ℝ)
    (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w) (hn : w + 6 < c * (n : ℝ)) :
    ∀ i : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (i.castAdd 1))
      (nbhd2 (axisPlanePoint (i.castAdd 1) ''
        (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube))) := by
  intro i
  apply (planarHistory_cubeBox_axisEmbedding n Θ₁ Θ₂ (i.castAdd 1) c hc hc1 hθ₁ hθ₂
    (fun j => (L j - 1) - 2) (fun j => (U j + 1) + 2) (w+6) ?_ hn).mono
    (planarHistory_nbhd2_projection_box_subset (i.castAdd 1) _ _)
  intro j
  have hh := hw j
  push_cast at hh ⊢
  linarith

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryBoxEmbedding

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_cubeBox_coordinate_width`

```lean
theorem planarHistory_cubeBox_coordinate_width (L U: Fin 3 → ℤ) (w: ℝ)
 (hw: ∀ j, ((U j - L j: ℤ): ℝ) ≤ w)
 (x y: Cube) (hx: x ∈ planarHistory_cubeBox L U)
 (hy: y ∈ planarHistory_cubeBox L U) (j: Fin 3):
 |(cubeCoord x j: ℝ) - (cubeCoord y j: ℝ)| ≤ w
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_cubeBox_projection_width`

```lean
theorem planarHistory_cubeBox_projection_width (i: Fin 3) (L U: Fin 3 → ℤ) (w: ℝ)
 (hw: ∀ j, ((U j - L j: ℤ): ℝ) ≤ w)
 (x y: Square) (hx: x ∈ axisPlanePoint i '' (planarHistory_cubeBox L U: Set Cube))
 (hy: y ∈ axisPlanePoint i '' (planarHistory_cubeBox L U: Set Cube)):
 max |(x.1 : ℝ) - (y.1 : ℝ)| |(x.2 : ℝ) - (y.2 : ℝ)| ≤ w
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_cubeBox_axisEmbedding`

```lean
theorem planarHistory_cubeBox_axisEmbedding (n Θ₁ Θ₂ : ℕ+) (i: Fin 3)
 (c: ℝ) (hc: 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n: ℝ) ≤ Θ₁)
 (hθ₂ : c * (n: ℝ) ≤ Θ₂) (L U: Fin 3 → ℤ) (w: ℝ)
 (hw: ∀ j, ((U j - L j: ℤ): ℝ) ≤ w) (hn: w < c * (n: ℝ)):
 Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i)
 (axisPlanePoint i '' (planarHistory_cubeBox L U: Set Cube))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_cubeBox_physicalEmbedding`

```lean
theorem planarHistory_cubeBox_physicalEmbedding (n Θ₁ Θ₂ : ℕ+) (L U: Fin 3 → ℤ)
 (w: ℝ) (hw: ∀ j, ((U j - L j: ℤ): ℝ) ≤ w) (hn: w < (n: ℝ)):
 Set.InjOn (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (planarHistory_cubeBox L U: Set Cube)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_cubeBox_confinementEmbedding`

```lean
theorem planarHistory_cubeBox_confinementEmbedding (n Θ₁ Θ₂ : ℕ+)
 (c: ℝ) (hc: 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n: ℝ) ≤ Θ₁)
 (hθ₂ : c * (n: ℝ) ≤ Θ₂) (L U: Fin 3 → ℤ) (w: ℝ)
 (hw: ∀ j, ((U j - L j: ℤ): ℝ) ≤ w) (hn: w + 6 < c * (n: ℝ)):
 ∀ i: Fin 2, Set.InjOn
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ (i.castAdd 1))
 (nbhd2 (axisPlanePoint (i.castAdd 1) ''
 (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1): Set Cube)))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
