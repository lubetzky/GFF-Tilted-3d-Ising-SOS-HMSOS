-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicOuterBox

/-! # Actual inner support sheet from confined intermediate-face orbits

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Every actual inner reference-face orbit is
represented in the confined intermediate mask. The complete inner normal
dots and their neighboring slots determine one physical support sheet;
the actual final patch is unchanged outside its quotient image.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicInnerSheetFaceEq : DecidableEq OrientedReferenceFace := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- Select actual second-stage columns from the confined intermediate
normal faces, using each actual inner quotient support. -/
def planarHistory_periodicInnerSupportSheet (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (A : Finset OrientedReferenceFace) : Finset Square :=
  (A.filter (fun q => q.1.2 = 1 ∧ ∃ g : HistoryInnerDefect h,
    (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 1) ∈ g.1.support)).image
      (fun q => axisPlanePoint 1 q.1.1)

/-- All actual inner quotient columns are covered by the physical sheet
of the confined intermediate-face mask. -/
theorem planarHistory_periodicInnerSupportSheet_covers
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (A : Finset OrientedReferenceFace)
    (himages : ∀ g : HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
      ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q)
    (g : HistoryInnerDefect h) :
    (g.1.support : Set _) ⊆ (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) ''
      (planarHistory_periodicInnerSupportSheet h A : Set Square) := by
  intro v hv
  induction v using Quotient.inductionOn with
  | h v =>
    let f := fun v => charge (axisDefectSupport.axisFiber 1 h.intermediate v)
    have hg : AxisHeightGraph 1 h.intermediate f := axisHeightGraph_of_antitone 1 h.intermediate
      (planarHistory_hmsos_orders _ h.intermediateHmsos).1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec h.intermediatePeriodic) 1)
    let q := axisColumnDot 1 v (f v)
    have hq : q ∈ historyInnerFootprint h g := axisColumnDot_mem 1 h.intermediate f hg _ v
      (mem_nbhd2_of_sqStarDist_le hv (by simp [sqStarDist_eq_supDist]))
    obtain ⟨r, hr, her⟩ := himages g q hq
    have hl := planarHistory_faceOrbit_labels n Θ₁ Θ₂ 1 r q her
    have hrn : r.1.2 = 1 := hl.1
    have hslot : (QuotientAddGroup.mk (axisPlanePoint 1 r.1.1) : AxisSquareTorus n Θ₁ Θ₂ 1) =
        QuotientAddGroup.mk v := by simpa only [q, axisColumnDot, axisColumnCube_plane] using hl.2.1
    refine ⟨axisPlanePoint 1 r.1.1, ?_, hslot⟩
    apply Finset.mem_image.mpr
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, hrn, ⟨g, ?_⟩⟩, rfl⟩
    rwa [hslot]

/-- Every complete normal dot neighboring the actual inner support sheet
is recovered in the actual intermediate mask from its full face orbit. -/
theorem planarHistory_periodicInnerSupportSheet_dots
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (A : Finset OrientedReferenceFace)
    (hA : (A : Set _) ⊆ orientedReferenceFaces h.intermediate)
    (himages : ∀ g : HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
      ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q)
    (V : Set Square) (hAV : ∀ q ∈ A, axisPlanePoint 1 q.1.1 ∈ V)
    (hNV : nbhd2 (planarHistory_periodicInnerSupportSheet h A : Set Square) ⊆ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) V)
    (v : Square) (hv : v ∈ nbhd2 (planarHistory_periodicInnerSupportSheet h A : Set Square)) :
    axisColumnDot 1 v (charge (axisDefectSupport.axisFiber 1 h.intermediate v)) ∈ A := by
  let f := fun v => charge (axisDefectSupport.axisFiber 1 h.intermediate v)
  have hg : AxisHeightGraph 1 h.intermediate f := axisHeightGraph_of_antitone 1 h.intermediate
    (planarHistory_hmsos_orders _ h.intermediateHmsos).1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ (Classical.choose_spec h.intermediatePeriodic) 1)
  obtain ⟨w, hw, hdist⟩ := mem_nbhd2_exists hv
  obtain ⟨r, hr, hrw⟩ := Finset.mem_image.mp hw
  obtain ⟨_, _, g, hgw⟩ := Finset.mem_filter.mp hr
  have hwS : w ∈ axisSupportLift 1 g.1.support := by
    change (QuotientAddGroup.mk w : AxisSquareTorus n Θ₁ Θ₂ 1) ∈ g.1.support
    rwa [← hrw]
  have hq : axisColumnDot 1 v (f v) ∈ historyInnerFootprint h g := axisColumnDot_mem 1 h.intermediate f hg _ v
    (mem_nbhd2_of_sqStarDist_le hwS hdist)
  exact planarHistory_normalDot_mem_of_orbitContainment 1 h.intermediate f hg (A : Set _) hA
    V hAV hV v (hNV hv) (himages g _ hq)

/-- The actual final field equals its actual intermediate reference off
the quotient image of the full inner support sheet. -/
theorem planarHistory_periodicFinal_eq_off_sheet
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (A : Finset OrientedReferenceFace)
    (himages : ∀ g : HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
      ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q)
    (c : Cube)
    (hc : (QuotientAddGroup.mk (axisPlanePoint 1 c) : AxisSquareTorus n Θ₁ Θ₂ 1) ∉
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) ''
        (planarHistory_periodicInnerSupportSheet h A : Set Square)) :
    h.finalSurface c = h.intermediate c := by
  rw [h.finalIsPatch]
  apply combineAxisDefectFamily_eq_off_support
  intro g hg hcg
  exact hc (planarHistory_periodicInnerSupportSheet_covers h A himages ⟨g, hg⟩ hcg)

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicInnerSheet

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_periodicInnerSupportSheet`

```lean
def planarHistory_periodicInnerSupportSheet (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (A: Finset OrientedReferenceFace): Finset Square
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicInnerSupportSheet_covers`

```lean
theorem planarHistory_periodicInnerSupportSheet_covers
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (A: Finset OrientedReferenceFace)
 (himages: ∀ g: HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
 ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q)
 (g: HistoryInnerDefect h):
 (g.1.support: Set _) ⊆ (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 1) ''
 (planarHistory_periodicInnerSupportSheet h A: Set Square)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicInnerSupportSheet_dots`

```lean
theorem planarHistory_periodicInnerSupportSheet_dots
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (A: Finset OrientedReferenceFace)
 (hA: (A: Set _) ⊆ orientedReferenceFaces h.intermediate)
 (himages: ∀ g: HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
 ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q)
 (V: Set Square) (hAV: ∀ q ∈ A, axisPlanePoint 1 q.1.1 ∈ V)
 (hNV: nbhd2 (planarHistory_periodicInnerSupportSheet h A: Set Square) ⊆ V)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 1) V)
 (v: Square) (hv: v ∈ nbhd2 (planarHistory_periodicInnerSupportSheet h A: Set Square)):
 axisColumnDot 1 v (charge (axisDefectSupport.axisFiber 1 h.intermediate v)) ∈ A
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicFinal_eq_off_sheet`

```lean
theorem planarHistory_periodicFinal_eq_off_sheet
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (A: Finset OrientedReferenceFace)
 (himages: ∀ g: HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
 ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
 quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q)
 (c: Cube)
 (hc: (QuotientAddGroup.mk (axisPlanePoint 1 c): AxisSquareTorus n Θ₁ Θ₂ 1) ∉
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 1) ''
 (planarHistory_periodicInnerSupportSheet h A: Set Square)):
 h.finalSurface c = h.intermediate c
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
