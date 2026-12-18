-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ColumnComponent
public import TiltedIsing.Impl.Interface.BaseComponents

/-! # Anchoring third-stage defects to the lower history

§3.3.3 [`sec:interface-components`]. Both kinds of assigned footprint are evaluated on the
same final reference, so a shared horizontal face joins the base objects.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- A vertical neighborhood footprint contains the final reference dot
on each of its columns (§3.3.3 [`sec:interface-components`]). -/
theorem interfaceBaseAssignedFootprint_columnFace (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface)) (δ : ↥F)
    (z : Square) (hz : z ∈ nbhd2 (axisSupportLift 2 δ.val.support)) :
    columnReferenceFace φ.1 z ∈ interfaceBaseAssignedFootprint h F (Sum.inr δ) := by
  obtain ⟨M, hM⟩ := φ.property
  have hgφ := graphConfiguration_of_verticalAntitone φ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM 2) hφ.2.2
  exact ⟨columnReferenceFace_mem φ.1 hgφ z, hz, by
    simpa [columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec] using hz⟩

/-- Unequal graph heights force a spin change in one of the two lower stages. -/
theorem history_column_changed_of_height_ne (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (z : Square) (hne : TiltedIsing.columnHeight h.finalSurface z ≠
      TiltedIsing.columnHeight φ.1 z) :
    (∃ k : ℤ, h.intermediate (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)) ∨
      (∃ k : ℤ, h.finalSurface (z.1, z.2, k) ≠ h.intermediate (z.1, z.2, k)) := by
  obtain ⟨M, hM⟩ := φ.property
  obtain ⟨N, hN⟩ := h.finalPeriodic
  have hgφ := graphConfiguration_of_verticalAntitone φ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM 2) hφ.2.2
  have hgS := graphConfiguration_of_verticalAntitone h.finalSurface
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N h.finalSurface hN 2) h.finalSos
  let k := min (TiltedIsing.columnHeight h.finalSurface z) (TiltedIsing.columnHeight φ.1 z)
  have hk : h.finalSurface (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k) :=
    (graph_spin_ne_iff_interval _ _ hgS hgφ z k).mpr (by dsimp [k]; omega)
  by_cases hi : h.intermediate (z.1, z.2, k) = φ.1 (z.1, z.2, k)
  · exact Or.inr ⟨k, fun he => hk (he.trans hi)⟩
  · exact Or.inl ⟨k, hi⟩

/-- `sec:interface#column-anchoring`, §3.3 [`sec:interface`]. On every neighborhood
column changed by the lower history, its unique responsible component shares
the horizontal final-reference face with the third-stage defect and joins it.
On every other column the SOS and final-reference dots agree. -/
theorem interface_columnAnchoring (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface)) (δ : ↥F) :
    ∀ z ∈ nbhd2 (axisSupportLift 2 δ.val.support),
      (TiltedIsing.columnHeight h.finalSurface z ≠ TiltedIsing.columnHeight φ.1 z →
        ∃! C : (historyOverlapGraph h).ConnectedComponent,
          (columnReferenceFace φ.1 z ∈ historyFootprint h C ∧
            ∀ d : HistoryDefect h, historyDefectChangesColumn h z d → d ∈ C.supp) ∧
          columnReferenceFace φ.1 z ∈ interfaceBaseAssignedFootprint h F (Sum.inr δ) ∧
          (interfaceBaseOverlapGraph h F).Adj (Sum.inl C) (Sum.inr δ)) ∧
      (TiltedIsing.columnHeight h.finalSurface z = TiltedIsing.columnHeight φ.1 z →
        (∀ k : ℤ, h.finalSurface (z.1, z.2, k) = φ.1 (z.1, z.2, k)) ∧
        columnReferenceFace h.finalSurface z = columnReferenceFace φ.1 z) := by
  intro z hz
  constructor
  · intro hne
    obtain ⟨C, hC, hu⟩ := sosColumnComponent h z (history_column_changed_of_height_ne h z hne)
    have hδ := interfaceBaseAssignedFootprint_columnFace h F δ z hz
    refine ⟨C, ⟨hC, hδ, ?_⟩, ?_⟩
    · exact ⟨Sum.inl_ne_inr, columnReferenceFace φ.1 z, hC.1, hδ⟩
    · intro D hD
      exact hu D hD.1
  · intro he
    refine ⟨?_, by simp [columnReferenceFace, he]⟩
    obtain ⟨M, hM⟩ := φ.property
    obtain ⟨N, hN⟩ := h.finalPeriodic
    have hgφ := graphConfiguration_of_verticalAntitone φ.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM 2) hφ.2.2
    have hgS := graphConfiguration_of_verticalAntitone h.finalSurface
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N h.finalSurface hN 2) h.finalSos
    intro k
    rw [hgS z k, hgφ z k, he]

end TiltedIsing.Impl.Interface

/-!
## `sec:interface#column-anchoring`

```lean
theorem interface_columnAnchoring (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (F: Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface)) (δ : ↥F):
 ∀ z ∈ nbhd2 (axisSupportLift 2 δ.val.support),
 (TiltedIsing.columnHeight h.finalSurface z ≠ TiltedIsing.columnHeight φ.1 z →
 ∃! C: (historyOverlapGraph h).ConnectedComponent,
 (columnReferenceFace φ.1 z ∈ historyFootprint h C ∧
 ∀ d: HistoryDefect h, historyDefectChangesColumn h z d → d ∈ C.supp) ∧
 columnReferenceFace φ.1 z ∈ interfaceBaseAssignedFootprint h F (Sum.inr δ) ∧
 (interfaceBaseOverlapGraph h F).Adj (Sum.inl C) (Sum.inr δ)) ∧
 (TiltedIsing.columnHeight h.finalSurface z = TiltedIsing.columnHeight φ.1 z →
 (∀ k: ℤ, h.finalSurface (z.1, z.2, k) = φ.1 (z.1, z.2, k)) ∧
 columnReferenceFace h.finalSurface z = columnReferenceFace φ.1 z)
```

* Lower two-step history: `h`, with the fixed `n Θ₁ Θ₂ φ hφ`.
* Third-stage defect over its actual SOS output: `δ : ↥F`, where `F` is a family of `AxisTorusDefect ... 2 h.finalSurface`.
* Every physical column in its two-square neighborhood: the outer `∀ z ∈ nbhd2 (axisSupportLift 2 δ.val.support)`.
* Nonzero SOS-to-reference displacement: the height inequality premise of the first clause.
* Unique responsible lower component containing all lower changes: `∃! C`, its horizontal-face membership and the universal `historyDefectChangesColumn` clause.
* The horizontal face lies in `F_δ`: the next assigned-footprint membership clause, evaluated on the final reference by `interfaceBaseAssignedFootprint`.
* The lower component joins the third-stage defect: the final `interfaceBaseOverlapGraph.Adj` clause.
* On every unchanged neighborhood column the SOS surface equals the reference: the universal spin equality in the second implication.
* Its horizontal reference face equals that of the SOS surface: the final face equality in the same implication. Walls are the complete reference walls between neighborhood columns, as fixed by `axisReferenceFootprint`.
* Constants: none. No activity, connected-lift, column-anchoring or uniformity hypothesis is assumed.

* `TiltedIsing/Impl/Interface/ColumnDisplacement.lean`.
* `TiltedIsing/Impl/Interface/ColumnComponent.lean`.
* `TiltedIsing/Impl/Interface/ColumnAnchoring.lean`.

The ready nodes taken are `lem:sos-column-component#outer-displacement`,
`lem:sos-column-component`, and `sec:interface#column-anchoring`.

Approach: graph configurations differ on a single vertical integer interval.
Patch membership and separation force consecutive sorting squares into one
actual family member. The argument permits repeated quotient squares.
For inner displacement, the intermediate horizontal face either is common
and has singleton carrier, or was created by that same outer defect and
carries its full outer footprint. Thus every lower defect changing a
column carries its original horizontal face. Shared-face overlap gives
its unique history component and anchors it to a third-stage footprint.

Successful targeted commands and terminal output:

```text
'TiltedIsing.Impl.Interface.sosColumnComponent_outerDisplacement' depends on axioms:
[propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Interface.sosColumnComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Interface.interface_columnAnchoring' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

Remaining obligations: the `QuotientActivityEstimate.lean` and
`QuotientCorrectCountGlobal.lean` remain absent at the check after the
anchoring build. There is no unconditional activity theorem to discharge
`interfacePositiveBudget_uniformFirstFiber_of_activityBound`; constant
306 and the uniform threshold reduction remain conditional. 
 These three new column results supply their
previously missing column-anchoring dependency, without pretending to
supply those other dependencies. No full first-fiber or positive-budget
proposition is claimed.
 -/

public section
namespace TiltedIsing.Impl.Interface
end TiltedIsing.Impl.Interface
