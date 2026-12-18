-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicCylinderBox

/-! # Physical-box confinement of periodic inner support cylinders

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Use the actual intermediate reference and
the actual final vertical order, retaining the inner sorting quotient and
its physical-period offsets throughout the sheet cut and sandwich.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The actual periodic inner cylinder is confined to the physical box
of its complete reference normal dots. Embedding is used solely at the
cut boundary, and the source retained order supplies the sandwich. -/
theorem planarHistory_periodicInnerCylinder_box {n Θ₁ Θ₂ : ℕ+}
    (τ H : Cube → Bool) (hτ₁ : AntitoneIn 1 τ) (hτ₂ : AntitoneIn 2 τ) (hH : AntitoneIn 2 H)
    (D : Finset Square) (V : Set Square) (hDV : (D : Set Square) ⊆ V)
    (hnear : ∀ x ∈ (D : Set Square), ∀ y, SqStarAdj x y → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) V)
    (P : Set OrientedReferenceFace)
    (hdots : ∀ v ∈ nbhd2 (D : Set Square), ∃ z : ℤ,
      τ (v.1, z, v.2) = true ∧ τ (v.1, z + 1, v.2) = false ∧
        (((v.1, z, v.2), (1 : Fin 3)), true) ∈ P)
    (hperiod : ∀ p c, H (c + physicalPeriods n Θ₁ Θ₂ p) = H c ∧
      τ (c + physicalPeriods n Θ₁ Θ₂ p) = τ c)
    (heq : ∀ c, (QuotientAddGroup.mk (axisPlanePoint 1 c) : AxisSquareTorus n Θ₁ Θ₂ 1) ∉
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) '' (D : Set Square) → H c = τ c)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ P, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (c : Cube) (hc : H c ≠ τ c) :
    (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_cubeBox L U : Set Cube) := by
  let σ := planarHistory_cylinderCut 1 (D : Set Square) τ H
  have hσ : AntitoneIn 2 σ := planarHistory_periodicCylinderCut_antitone 1 2 (by decide)
    τ H hτ₂ hH (D : Set Square) V hDV hnear hV heq
  obtain ⟨x, hxD, hx, he⟩ := planarHistory_periodicCylinder_change_representative 1 τ H
    (D : Set Square) hperiod heq c hc
  have hxσ : σ x ≠ τ x := by simpa only [σ, planarHistory_cylinderCut, if_pos hxD] using hx
  have hb := planarHistory_innerCylinder_box τ σ hτ₁ hσ D P hdots
    (fun x hx => by simp only [σ, planarHistory_cylinderCut, if_neg hx]) L U hbox x hxσ
  exact ⟨x, (planarHistory_mem_cubeBox L U x).mpr hb, he⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicInnerCylinderBox

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_periodicInnerCylinder_box`

```lean
theorem planarHistory_periodicInnerCylinder_box {n Θ₁ Θ₂ : ℕ+}
 (τ H: Cube → Bool) (hτ₁ : AntitoneIn 1 τ) (hτ₂ : AntitoneIn 2 τ) (hH: AntitoneIn 2 H)
 (D: Finset Square) (V: Set Square) (hDV: (D: Set Square) ⊆ V)
 (hnear: ∀ x ∈ (D: Set Square), ∀ y, SqStarAdj x y → y ∈ V)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 1) V)
 (P: Set OrientedReferenceFace)
 (hdots: ∀ v ∈ nbhd2 (D: Set Square), ∃ z: ℤ,
 τ (v.1, z, v.2) = true ∧ τ (v.1, z + 1, v.2) = false ∧
 (((v.1, z, v.2), (1 : Fin 3)), true) ∈ P)
 (hperiod: ∀ p c, H (c + physicalPeriods n Θ₁ Θ₂ p) = H c ∧
 τ (c + physicalPeriods n Θ₁ Θ₂ p) = τ c)
 (heq: ∀ c, (QuotientAddGroup.mk (axisPlanePoint 1 c): AxisSquareTorus n Θ₁ Θ₂ 1) ∉
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 1) '' (D: Set Square) → H c = τ c)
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
