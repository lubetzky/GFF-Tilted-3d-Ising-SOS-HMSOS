-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicCylinderCut

/-! # Physical-box confinement of actual periodic support cylinders

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A periodic changed sorting fiber has a
physical-period representative on the selected embedded support sheet.
The proved full-fiber cut and quantitative sandwich then confine every
changed physical orbit to one finite coordinate box.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- A literal finite physical coordinate box, with no energy cutoff. -/
def planarHistory_cubeBox (L U : Fin 3 → ℤ) : Finset Cube :=
  (Finset.Icc (L 0) (U 0)).product
    ((Finset.Icc (L 1) (U 1)).product (Finset.Icc (L 2) (U 2)))

/-- Membership in the physical box is exactly its three coordinate bounds. -/
theorem planarHistory_mem_cubeBox (L U : Fin 3 → ℤ) (c : Cube) :
    c ∈ planarHistory_cubeBox L U ↔ ∀ j : Fin 3, L j ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j := by
  rcases c with ⟨x, y, z⟩
  constructor
  · intro h j
    have hp := Finset.mem_product.mp h
    have hp' := Finset.mem_product.mp hp.2
    fin_cases j
    · exact Finset.mem_Icc.mp hp.1
    · exact Finset.mem_Icc.mp hp'.1
    · exact Finset.mem_Icc.mp hp'.2
  · intro h
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (h 0),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (h 1), Finset.mem_Icc.mpr (h 2)⟩⟩

/-- A changed actual periodic fiber has a representative on the selected
support sheet. Both complete spin values and the physical orbit are retained. -/
theorem planarHistory_periodicCylinder_change_representative {n Θ₁ Θ₂ : ℕ+}
    (i : Fin 3) (τ H : Cube → Bool) (D : Set Square)
    (hperiod : ∀ p c, H (c + physicalPeriods n Θ₁ Θ₂ p) = H c ∧
      τ (c + physicalPeriods n Θ₁ Θ₂ p) = τ c)
    (heq : ∀ c, (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∉
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D → H c = τ c)
    (c : Cube) (hc : H c ≠ τ c) :
    ∃ x : Cube, axisPlanePoint i x ∈ D ∧ H x ≠ τ x ∧
      (QuotientAddGroup.mk x : Cube ⧸ physicalLattice n Θ₁ Θ₂) = QuotientAddGroup.mk c := by
  have hm : (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D := by
    by_contra hn
    exact hc (heq c hn)
  obtain ⟨v, hv, he⟩ := hm
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
  let δ := physicalPeriods n Θ₁ Θ₂ p
  have hx : axisPlanePoint i (c + δ) = v := by
    have hproj : axisPlanePoint i (c + δ) = axisPlanePoint i c + axisPlanePoint i δ :=
      (axisProjection i).map_add c δ
    rw [hproj]
    change axisPlanePoint i c + axisPeriodMap n Θ₁ Θ₂ i p = v
    rw [hp]
    abel
  refine ⟨c + δ, hx ▸ hv, ?_, ?_⟩
  · rw [(hperiod p c).1, (hperiod p c).2]
    exact hc
  · apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change c + δ - c ∈ physicalLattice n Θ₁ Θ₂
    simpa only [add_sub_cancel_left] using
      (show δ ∈ physicalLattice n Θ₁ Θ₂ from ⟨p, rfl⟩)

/-- The actual periodic outer cylinder is confined to the physical box
of its complete reference normal dots. Embedding is used solely at the
cut boundary, and the source retained order supplies the sandwich. -/
theorem planarHistory_periodicOuterCylinder_box {n Θ₁ Θ₂ : ℕ+}
    (τ H : Cube → Bool) (hτ₀ : AntitoneIn 0 τ) (hτ₁ : AntitoneIn 1 τ) (hH : AntitoneIn 1 H)
    (D : Finset Square) (V : Set Square) (hDV : (D : Set Square) ⊆ V)
    (hnear : ∀ x ∈ (D : Set Square), ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) V)
    (P : Set OrientedReferenceFace)
    (hdots : ∀ v ∈ nbhd2 (D : Set Square), ∃ z : ℤ,
      τ (z, v.1, v.2) = true ∧ τ (z + 1, v.1, v.2) = false ∧
        (((z, v.1, v.2), (0 : Fin 3)), true) ∈ P)
    (hperiod : ∀ p c, H (c + physicalPeriods n Θ₁ Θ₂ p) = H c ∧
      τ (c + physicalPeriods n Θ₁ Θ₂ p) = τ c)
    (heq : ∀ c, (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∉
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) '' (D : Set Square) → H c = τ c)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ P, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (c : Cube) (hc : H c ≠ τ c) :
    (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_cubeBox L U : Set Cube) := by
  let σ := planarHistory_cylinderCut 0 (D : Set Square) τ H
  have hσ : AntitoneIn 1 σ := planarHistory_periodicCylinderCut_antitone 0 1 (by decide)
    τ H hτ₁ hH (D : Set Square) V hDV hnear hV heq
  obtain ⟨x, hxD, hx, he⟩ := planarHistory_periodicCylinder_change_representative 0 τ H
    (D : Set Square) hperiod heq c hc
  have hxσ : σ x ≠ τ x := by simpa only [σ, planarHistory_cylinderCut, if_pos hxD] using hx
  have hb := planarHistory_outerCylinder_box τ σ hτ₀ hσ D P hdots
    (fun x hx => by simp only [σ, planarHistory_cylinderCut, if_neg hx]) L U hbox x hxσ
  exact ⟨x, (planarHistory_mem_cubeBox L U x).mpr hb, he⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicCylinderBox

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_cubeBox`

```lean
def planarHistory_cubeBox (L U: Fin 3 → ℤ): Finset Cube
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_mem_cubeBox`

```lean
theorem planarHistory_mem_cubeBox (L U: Fin 3 → ℤ) (c: Cube):
 c ∈ planarHistory_cubeBox L U ↔ ∀ j: Fin 3, L j ≤ cubeCoord c j ∧ cubeCoord c j ≤ U j
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicCylinder_change_representative`

```lean
theorem planarHistory_periodicCylinder_change_representative {n Θ₁ Θ₂ : ℕ+}
 (i: Fin 3) (τ H: Cube → Bool) (D: Set Square)
 (hperiod: ∀ p c, H (c + physicalPeriods n Θ₁ Θ₂ p) = H c ∧
 τ (c + physicalPeriods n Θ₁ Θ₂ p) = τ c)
 (heq: ∀ c, (QuotientAddGroup.mk (axisPlanePoint i c): AxisSquareTorus n Θ₁ Θ₂ i) ∉
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D → H c = τ c)
 (c: Cube) (hc: H c ≠ τ c):
 ∃ x: Cube, axisPlanePoint i x ∈ D ∧ H x ≠ τ x ∧
 (QuotientAddGroup.mk x: Cube ⧸ physicalLattice n Θ₁ Θ₂) = QuotientAddGroup.mk c
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicOuterCylinder_box`

```lean
theorem planarHistory_periodicOuterCylinder_box {n Θ₁ Θ₂ : ℕ+}
 (τ H: Cube → Bool) (hτ₀ : AntitoneIn 0 τ) (hτ₁ : AntitoneIn 1 τ) (hH: AntitoneIn 1 H)
 (D: Finset Square) (V: Set Square) (hDV: (D: Set Square) ⊆ V)
 (hnear: ∀ x ∈ (D: Set Square), ∀ y, SqStarAdj x y → y ∈ V)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 0) V)
 (P: Set OrientedReferenceFace)
 (hdots: ∀ v ∈ nbhd2 (D: Set Square), ∃ z: ℤ,
 τ (z, v.1, v.2) = true ∧ τ (z + 1, v.1, v.2) = false ∧
 (((z, v.1, v.2), (0 : Fin 3)), true) ∈ P)
 (hperiod: ∀ p c, H (c + physicalPeriods n Θ₁ Θ₂ p) = H c ∧
 τ (c + physicalPeriods n Θ₁ Θ₂ p) = τ c)
 (heq: ∀ c, (QuotientAddGroup.mk (axisPlanePoint 0 c): AxisSquareTorus n Θ₁ Θ₂ 0) ∉
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 0) '' (D: Set Square) → H c = τ c)
 (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ P, ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (c: Cube) (hc: H c ≠ τ c):
 (QuotientAddGroup.mk c: Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
 (planarHistory_cubeBox L U: Set Cube)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
