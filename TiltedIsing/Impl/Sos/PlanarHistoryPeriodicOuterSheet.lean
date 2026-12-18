-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPatternFaces
public import TiltedIsing.Impl.Sos.PlanarHistoryCarrierEquiv

/-! # The actual outer-support sheet of a contributing periodic history

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Select the reference normal dots of the
prescribed physical pattern whose quotient columns are actual outer
support columns. Every source outer support is covered by this sheet;
embedded neighboring normal dots recover their complete physical lifts.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicOuterSheetFaceEq : DecidableEq OrientedReferenceFace := Classical.decEq _
local instance planarHistoryPeriodicOuterSheetTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+}

/-- The full physical reference-face mask above a finite planar pattern. -/
def planarHistory_periodicPatternFaces (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (Q : Finset (HexVertex × HexVertex)) : Finset OrientedReferenceFace :=
  (planarHistory_patternFaces_finite (planarHistory_reference φ hφ) Q).toFinset

/-- This finite face mask is literally the complete physical reference lift. -/
theorem planarHistory_periodicPatternFaces_coe (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (Q : Finset (HexVertex × HexVertex)) :
    (planarHistory_periodicPatternFaces φ hφ Q : Set _) =
      {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q} :=
  Set.Finite.coe_toFinset _

/-- Select actual outer support columns from actual reference normal dots
of the prescribed physical pattern, retaining their physical representatives. -/
def planarHistory_periodicOuterSupportSheet (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (Q : Finset (HexVertex × HexVertex)) : Finset Square :=
  ((planarHistory_periodicPatternFaces φ hφ Q).filter (fun q => q.1.2 = 0 ∧
    ∃ a : HistoryOuterDefect h, (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) :
      AxisSquareTorus n Θ₁ Θ₂ 0) ∈ a.1.support)).image (fun q => axisPlanePoint 0 q.1.1)

/-- Every actual outer quotient support column has a representative in
the selected physical sheet, by the exact source summand-union test. -/
theorem planarHistory_periodicOuterSupportSheet_covers {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (Q : Finset (HexVertex × HexVertex))
    (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hi : sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
    (a : HistoryOuterDefect h) :
    (a.1.support : Set _) ⊆ (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) ''
      (planarHistory_periodicOuterSupportSheet φ hφ h Q : Set Square) := by
  intro v hv
  induction v using Quotient.inductionOn with
  | h v =>
    let f := fun v => charge (axisDefectSupport.axisFiber 0 φ.1 v)
    have hg : AxisHeightGraph 0 φ.1 f := axisHeightGraph_of_antitone 0 φ.1 hφ.1
      ((planarHistory_reference φ hφ).ends 0)
    let q := axisColumnDot 0 v (f v)
    have hq : q ∈ historyOuterFootprint h a := axisColumnDot_mem 0 φ.1 f hg _ v
      (mem_nbhd2_of_sqStarDist_le hv (by simp [sqStarDist_eq_supDist]))
    have ht := planarHistory_periodicFootprint_subset_of_summandIncluded B h _ hi (Sum.inl a) q hq
    obtain ⟨r, hr, her⟩ := planarHistory_periodicPatternFace_representative φ hφ Q hQ q hq.1 ht
    have hrA : r ∈ planarHistory_periodicPatternFaces φ hφ Q := by
      change r ∈ (planarHistory_periodicPatternFaces φ hφ Q : Set _)
      rw [planarHistory_periodicPatternFaces_coe]
      exact hr
    have hl := planarHistory_faceOrbit_labels n Θ₁ Θ₂ 0 r q her
    have hrn : r.1.2 = 0 := hl.1
    have hslot : (QuotientAddGroup.mk (axisPlanePoint 0 r.1.1) : AxisSquareTorus n Θ₁ Θ₂ 0) =
        QuotientAddGroup.mk v := by simpa only [q, axisColumnDot, axisColumnCube_plane] using hl.2.1
    refine ⟨axisPlanePoint 0 r.1.1, ?_, hslot⟩
    apply Finset.mem_image.mpr
    refine ⟨r, Finset.mem_filter.mpr ⟨hrA, hrn, ⟨a, ?_⟩⟩, rfl⟩
    rwa [hslot]

/-- All neighboring normal dots of the actual outer support sheet are
literal physical dots in the prescribed pattern once their slots embed. -/
theorem planarHistory_periodicOuterSupportSheet_dots {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (Q : Finset (HexVertex × HexVertex))
    (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hi : sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
    (V : Set Square)
    (hAV : ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, axisPlanePoint 0 q.1.1 ∈ V)
    (hNV : nbhd2 (planarHistory_periodicOuterSupportSheet φ hφ h Q : Set Square) ⊆ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) V)
    (v : Square) (hv : v ∈ nbhd2 (planarHistory_periodicOuterSupportSheet φ hφ h Q : Set Square)) :
    axisColumnDot 0 v (charge (axisDefectSupport.axisFiber 0 φ.1 v)) ∈
      planarHistory_periodicPatternFaces φ hφ Q := by
  let f := fun v => charge (axisDefectSupport.axisFiber 0 φ.1 v)
  have hg : AxisHeightGraph 0 φ.1 f := axisHeightGraph_of_antitone 0 φ.1 hφ.1
    ((planarHistory_reference φ hφ).ends 0)
  obtain ⟨w, hw, hdist⟩ := mem_nbhd2_exists hv
  obtain ⟨r, hr, hrw⟩ := Finset.mem_image.mp hw
  obtain ⟨_, _, a, ha⟩ := Finset.mem_filter.mp hr
  have hwS : w ∈ axisSupportLift 0 a.1.support := by
    change (QuotientAddGroup.mk w : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ a.1.support
    rwa [← hrw]
  have hq : axisColumnDot 0 v (f v) ∈ historyOuterFootprint h a := axisColumnDot_mem 0 φ.1 f hg _ v
    (mem_nbhd2_of_sqStarDist_le hwS hdist)
  have ht := planarHistory_periodicFootprint_subset_of_summandIncluded B h _ hi
    (Sum.inl a) (axisColumnDot 0 v (f v)) hq
  obtain ⟨s, hs, hes⟩ := planarHistory_periodicPatternFace_representative φ hφ Q hQ _ hq.1 ht
  change axisColumnDot 0 v (f v) ∈ (planarHistory_periodicPatternFaces φ hφ Q : Set _)
  have hA : (planarHistory_periodicPatternFaces φ hφ Q : Set _) ⊆ orientedReferenceFaces φ.1 := by
    intro q hq
    rw [planarHistory_periodicPatternFaces_coe] at hq
    exact hq.1
  apply planarHistory_normalDot_mem_of_orbitContainment 0 φ.1 f hg
    (planarHistory_periodicPatternFaces φ hφ Q : Set _) hA V hAV hV v (hNV hv)
  refine ⟨s, ?_, hes⟩
  rw [planarHistory_periodicPatternFaces_coe]
  exact hs

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicOuterSheet

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_periodicPatternFaces`

```lean
def planarHistory_periodicPatternFaces (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (hφ : IsMonotoneSurface φ.1) (Q: Finset (HexVertex × HexVertex)): Finset OrientedReferenceFace
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicPatternFaces_coe`

```lean
theorem planarHistory_periodicPatternFaces_coe (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (hφ : IsMonotoneSurface φ.1) (Q: Finset (HexVertex × HexVertex)):
 (planarHistory_periodicPatternFaces φ hφ Q: Set _) =
 {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Q}
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicOuterSupportSheet`

```lean
def planarHistory_periodicOuterSupportSheet (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (hφ : IsMonotoneSurface φ.1) (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (Q: Finset (HexVertex × HexVertex)): Finset Square
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicOuterSupportSheet_covers`

```lean
theorem planarHistory_periodicOuterSupportSheet_covers {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (Q: Finset (HexVertex × HexVertex))
 (hQ: (Q: Set _) ⊆ surfacePlaquetteImage φ.1)
 (hi: sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
 (a: HistoryOuterDefect h):
 (a.1.support: Set _) ⊆ (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 0) ''
 (planarHistory_periodicOuterSupportSheet φ hφ h Q: Set Square)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicOuterSupportSheet_dots`

```lean
theorem planarHistory_periodicOuterSupportSheet_dots {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ) (Q: Finset (HexVertex × HexVertex))
 (hQ: (Q: Set _) ⊆ surfacePlaquetteImage φ.1)
 (hi: sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
 (V: Set Square)
 (hAV: ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, axisPlanePoint 0 q.1.1 ∈ V)
 (hNV: nbhd2 (planarHistory_periodicOuterSupportSheet φ hφ h Q: Set Square) ⊆ V)
 (hV: Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ 0) V)
 (v: Square) (hv: v ∈ nbhd2 (planarHistory_periodicOuterSupportSheet φ hφ h Q: Set Square)):
 axisColumnDot 0 v (charge (axisDefectSupport.axisFiber 0 φ.1 v)) ∈
 planarHistory_periodicPatternFaces φ hφ Q
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
