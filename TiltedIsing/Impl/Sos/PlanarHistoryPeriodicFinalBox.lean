-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicIntermediateFaces

/-! # Actual periodic final-state confinement from confined inner face orbits

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Instantiate the second full-fiber sandwich
on the actual inner support sheet. The raw face-orbit confinement used
here is proved from the actual source summand in the preceding module.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The actual final changes relative to the actual intermediate are
confined by the full physical intermediate-face mask, once its inner
normal-dot neighborhood embeds. -/
theorem planarHistory_periodicFinal_relative_box {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (A : Finset OrientedReferenceFace)
    (hA : (A : Set _) ⊆ orientedReferenceFaces h.intermediate)
    (himages : ∀ g : HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
      ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q)
    (V : Set Square) (hAV : ∀ q ∈ A, axisPlanePoint 1 q.1.1 ∈ V)
    (hNV : nbhd2 (planarHistory_periodicInnerSupportSheet h A : Set Square) ⊆ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) V)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ A, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (c : Cube) (hc : h.finalSurface c ≠ h.intermediate c) :
    (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_cubeBox L U : Set Cube) := by
  let D := planarHistory_periodicInnerSupportSheet h A
  let f := fun v => charge (axisDefectSupport.axisFiber 1 h.intermediate v)
  have horders := planarHistory_hmsos_orders _ h.intermediateHmsos
  have hg : AxisHeightGraph 1 h.intermediate f := axisHeightGraph_of_antitone 1 h.intermediate horders.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec h.intermediatePeriodic) 1)
  have hdots : ∀ v ∈ nbhd2 (D : Set Square), ∃ z : ℤ,
      h.intermediate (v.1, z, v.2) = true ∧ h.intermediate (v.1, z + 1, v.2) = false ∧
        (((v.1, z, v.2), (1 : Fin 3)), true) ∈ (A : Set _) := by
    intro v hv
    have hq := planarHistory_periodicInnerSupportSheet_dots h A hA himages V hAV hNV hV v hv
    refine ⟨f v - 1, ?_, ?_, hq⟩
    · simpa [axisColumnCube, axisDefectSupport.axisFiberBase, setCubeCoord] using hg v (f v - 1)
    · simpa [axisColumnCube, axisDefectSupport.axisFiberBase, setCubeCoord] using hg v (f v)
  apply planarHistory_periodicInnerCylinder_box h.intermediate h.finalSurface horders.1 horders.2 h.finalSos
    D V
    (fun v hv => hNV (mem_nbhd2_of_sqStarDist_le hv (by simp [sqStarDist_eq_supDist])))
    (fun v hv w hw => hNV (carried_mem_nbhd2_of_adjacent hv hw)) hV
    (A : Set _) hdots _ (planarHistory_periodicFinal_eq_off_sheet h A himages) L U hbox c hc
  intro p x
  exact ⟨tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec h.finalPeriodic) p x,
    tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec h.intermediatePeriodic) p x⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicFinalBox

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_periodicFinal_relative_box`

```lean
theorem planarHistory_periodicFinal_relative_box {n Θ₁ Θ₂ : ℕ+}
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (A: Finset OrientedReferenceFace)
 (hA: (A: Set _) ⊆ orientedReferenceFaces h.intermediate)
 (himages: ∀ g: HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
 ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q)
 (V: Set Square) (hAV: ∀ q ∈ A, axisPlanePoint 1 q.1.1 ∈ V)
 (hNV: nbhd2 (planarHistory_periodicInnerSupportSheet h A: Set Square) ⊆ V)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 1) V)
 (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ A, ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (c: Cube) (hc: h.finalSurface c ≠ h.intermediate c):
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
