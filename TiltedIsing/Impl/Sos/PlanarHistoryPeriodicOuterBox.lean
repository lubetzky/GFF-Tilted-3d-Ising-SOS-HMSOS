-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicOuterSheet

/-! # Actual periodic intermediate confinement from the source summand test

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The exact source history-union test supplies
the physical outer support sheet and every neighboring reference dot.
The sheet cut and quantitative sandwich confine every intermediate change
orbit to the prescribed original physical pattern box.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicOuterBoxTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The source HMSOS predicate supplies both actual retained coordinate orders. -/
theorem planarHistory_hmsos_orders (σ : Cube → Bool) (hσ : IsHMSOSSurface σ) :
    AntitoneIn 1 σ ∧ AntitoneIn 2 σ := by
  constructor
  · intro c
    have hh := hσ.2 c.1 c.2.1
    change σ (c.1, c.2.1 + 1, c.2.2) ≤ σ c
    rw [hσ.1 (c.1, c.2.1 + 1) c.2.2, hσ.1 (c.1, c.2.1) c.2.2]
    by_cases hz : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1 + 1)
    · have hz' := lt_of_lt_of_le hz hh
      simp [hz, hz']
    · simp [hz]
  · intro c
    change σ (c.1, c.2.1, c.2.2 + 1) ≤ σ c
    rw [hσ.1 (c.1, c.2.1) (c.2.2 + 1), hσ.1 (c.1, c.2.1) c.2.2]
    by_cases hz : c.2.2 + 1 < TiltedIsing.columnHeight σ (c.1, c.2.1)
    · have hz' : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1) := by omega
      simp [hz, hz']
    · simp [hz]

/-- The actual periodic intermediate is unchanged outside the quotient
image of the physical outer support sheet, by its full patch equation. -/
theorem planarHistory_periodicIntermediate_eq_off_sheet {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (Q : Finset (HexVertex × HexVertex))
    (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hi : sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
    (c : Cube)
    (hc : (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∉
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) ''
        (planarHistory_periodicOuterSupportSheet φ hφ h Q : Set Square)) :
    h.intermediate c = φ.1 c := by
  rw [h.intermediateIsPatch]
  apply combineAxisDefectFamily_eq_off_support
  intro d hd hcd
  exact hc (planarHistory_periodicOuterSupportSheet_covers B φ hφ h Q hQ hi ⟨d, hd⟩ hcd)

/-- Every actual periodic intermediate change orbit lies in the physical
coordinate box of the prescribed planar lift, once its transverse
normal-dot neighborhood embeds. No confinement premise is added. -/
theorem planarHistory_periodicIntermediate_box {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (Q : Finset (HexVertex × HexVertex))
    (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hi : sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
    (V : Set Square)
    (hAV : ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, axisPlanePoint 0 q.1.1 ∈ V)
    (hNV : nbhd2 (planarHistory_periodicOuterSupportSheet φ hφ h Q : Set Square) ⊆ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) V)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, ∀ j : Fin 3,
      L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (c : Cube) (hc : h.intermediate c ≠ φ.1 c) :
    (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_cubeBox L U : Set Cube) := by
  let D := planarHistory_periodicOuterSupportSheet φ hφ h Q
  let A := planarHistory_periodicPatternFaces φ hφ Q
  let f := fun v => charge (axisDefectSupport.axisFiber 0 φ.1 v)
  have hg : AxisHeightGraph 0 φ.1 f := axisHeightGraph_of_antitone 0 φ.1 hφ.1
    ((planarHistory_reference φ hφ).ends 0)
  have hdots : ∀ v ∈ nbhd2 (D : Set Square), ∃ z : ℤ,
      φ.1 (z, v.1, v.2) = true ∧ φ.1 (z + 1, v.1, v.2) = false ∧
        (((z, v.1, v.2), (0 : Fin 3)), true) ∈ (A : Set _) := by
    intro v hv
    have hq := planarHistory_periodicOuterSupportSheet_dots B φ hφ h Q hQ hi V hAV hNV hV v hv
    refine ⟨f v - 1, ?_, ?_, hq⟩
    · simpa [axisColumnCube, axisDefectSupport.axisFiberBase, setCubeCoord] using hg v (f v - 1)
    · simpa [axisColumnCube, axisDefectSupport.axisFiberBase, setCubeCoord] using hg v (f v)
  apply planarHistory_periodicOuterCylinder_box φ.1 h.intermediate hφ.1 hφ.2.1
    (planarHistory_hmsos_orders _ h.intermediateHmsos).1 D V
    (fun v hv => hNV (mem_nbhd2_of_sqStarDist_le hv (by simp [sqStarDist_eq_supDist])))
    (fun v hv w hw => hNV (carried_mem_nbhd2_of_adjacent hv hw)) hV
    (A : Set _) hdots _
    (planarHistory_periodicIntermediate_eq_off_sheet B φ hφ h Q hQ hi) L U hbox c hc
  intro p x
  exact ⟨tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec h.intermediatePeriodic) p x,
    tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec φ.2) p x⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicOuterBox

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_hmsos_orders`

```lean
theorem planarHistory_hmsos_orders (σ : Cube → Bool) (hσ : IsHMSOSSurface σ):
 AntitoneIn 1 σ ∧ AntitoneIn 2 σ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicIntermediate_eq_off_sheet`

```lean
theorem planarHistory_periodicIntermediate_eq_off_sheet {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (Q: Finset (HexVertex × HexVertex))
 (hQ: (Q: Set _) ⊆ surfacePlaquetteImage φ.1)
 (hi: sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
 (c: Cube)
 (hc: (QuotientAddGroup.mk (axisPlanePoint 0 c): AxisSquareTorus n Θ₁ Θ₂ 0) ∉
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 0) ''
 (planarHistory_periodicOuterSupportSheet φ hφ h Q: Set Square)):
 h.intermediate c = φ.1 c
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicIntermediate_box`

```lean
theorem planarHistory_periodicIntermediate_box {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (Q: Finset (HexVertex × HexVertex))
 (hQ: (Q: Set _) ⊆ surfacePlaquetteImage φ.1)
 (hi: sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
 (V: Set Square)
 (hAV: ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, axisPlanePoint 0 q.1.1 ∈ V)
 (hNV: nbhd2 (planarHistory_periodicOuterSupportSheet φ hφ h Q: Set Square) ⊆ V)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 0) V)
 (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, ∀ j: Fin 3,
 L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (c: Cube) (hc: h.intermediate c ≠ φ.1 c):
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
