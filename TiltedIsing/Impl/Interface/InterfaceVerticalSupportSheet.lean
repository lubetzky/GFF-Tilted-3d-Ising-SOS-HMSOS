-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceThirdStageTools

/-! # The vertical support sheet of a window history and its pinned reference dots

`lem:interface-perturbed-anchored-lifting`, §3.3.3 [`sec:interface-components`] (the footprint of a
third-stage defect is the set of reference faces over the two-square neighbourhood of its support) and
the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (anchoring).  This is the third-stage analogue of
`interfaceOuterSupportSheet` (`InterfaceWindowLowerLocalization`): for a complete history `K` whose old
base footprints lie in a window `W` covered by a finite set `A` of box faces, every column of the support of a
vertical defect has a representative in the sheet `interfaceVerticalSupportSheet K A` of box columns, and, once
the sheet and its two-square neighbourhood sit in a set `V` on which the column projection embeds, the
reference dot over every column of the neighbourhood of the sheet is a face of `A` itself (not merely a
translate), so its coordinates lie in the box.

PROVEN here: the sheet, `interfaceVerticalSupportSheet_covers`, `interfaceVerticalSupportSheet_dots`,
`interfaceInterface_eq_off_sheet`.  NOT here: the height bound of the changed cubes above their dots.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- Vertical support sheet: the box faces of normal `2` whose column is a column of a vertical support. -/
def interfaceVerticalSupportSheet (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A : Finset OrientedReferenceFace) : Finset Square :=
  (A.filter (fun q => q.1.2 = 2 ∧ ∃ d ∈ K.verticalDefects,
    (QuotientAddGroup.mk (axisPlanePoint 2 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ d.support)).image
      (fun q => axisPlanePoint 2 q.1.1)

section Sheet

variable (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (A : Finset OrientedReferenceFace)
  (hreps : ∀ d ∈ K.verticalDefects, ∀ q ∈ axisReferenceFootprint 2 φ.1
      (nbhd2 (axisSupportLift 2 d.support)),
    ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q)

include hreps

theorem interfaceVerticalSupportSheet_covers (d : AxisTorusDefect n Θ₁ Θ₂ 2 K.lower.finalSurface)
    (hd : d ∈ K.verticalDefects) :
    (d.support : Set _) ⊆ (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) ''
      (interfaceVerticalSupportSheet K A : Set Square) := by
  intro v hv
  induction v using Quotient.inductionOn with
  | h v =>
    let f := fun v => charge (axisDefectSupport.axisFiber 2 φ.1 v)
    have hg : AxisHeightGraph 2 φ.1 f := axisHeightGraph_of_antitone 2 φ.1 hφ.2.2
      ((planarHistory_reference φ hφ).ends 2)
    let q := axisColumnDot 2 v (f v)
    have hq : q ∈ axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support)) :=
      axisColumnDot_mem 2 φ.1 f hg _ v (mem_nbhd2_of_sqStarDist_le hv (by simp [sqStarDist_eq_supDist]))
    obtain ⟨r, hr, her⟩ := hreps d hd q hq
    have hl := planarHistory_faceOrbit_labels n Θ₁ Θ₂ 2 r q her
    have hrn : r.1.2 = 2 := hl.1
    have hslot : (QuotientAddGroup.mk (axisPlanePoint 2 r.1.1) : AxisSquareTorus n Θ₁ Θ₂ 2) =
        QuotientAddGroup.mk v := by simpa only [q, axisColumnDot, axisColumnCube_plane] using hl.2.1
    refine ⟨axisPlanePoint 2 r.1.1, ?_, hslot⟩
    apply Finset.mem_image.mpr
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, hrn, ⟨d, hd, ?_⟩⟩, rfl⟩
    rwa [hslot]

theorem interfaceVerticalSupportSheet_dots (hA : (A : Set _) ⊆ orientedReferenceFaces φ.1)
    (V : Set Square) (hAV : ∀ q ∈ A, axisPlanePoint 2 q.1.1 ∈ V)
    (hNV : nbhd2 (interfaceVerticalSupportSheet K A : Set Square) ⊆ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) V)
    (v : Square) (hv : v ∈ nbhd2 (interfaceVerticalSupportSheet K A : Set Square)) :
    axisColumnDot 2 v (charge (axisDefectSupport.axisFiber 2 φ.1 v)) ∈ A := by
  let f := fun v => charge (axisDefectSupport.axisFiber 2 φ.1 v)
  have hg : AxisHeightGraph 2 φ.1 f := axisHeightGraph_of_antitone 2 φ.1 hφ.2.2
    ((planarHistory_reference φ hφ).ends 2)
  obtain ⟨w, hw, hdist⟩ := mem_nbhd2_exists hv
  obtain ⟨r, hr, hrw⟩ := Finset.mem_image.mp hw
  obtain ⟨_, _, d, hd, hdw⟩ := Finset.mem_filter.mp hr
  have hwS : w ∈ axisSupportLift 2 d.support := by
    change (QuotientAddGroup.mk w : AxisSquareTorus n Θ₁ Θ₂ 2) ∈ d.support
    rwa [← hrw]
  have hq : axisColumnDot 2 v (f v) ∈ axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support)) :=
    axisColumnDot_mem 2 φ.1 f hg _ v (mem_nbhd2_of_sqStarDist_le hwS hdist)
  obtain ⟨s, hs, hes⟩ := hreps d hd _ hq
  exact Finset.mem_coe.mp (planarHistory_normalDot_mem_of_orbitContainment 2 φ.1 f hg (A : Set _) hA V
    hAV hV v (hNV hv) ⟨s, Finset.mem_coe.mpr hs, hes⟩)

/-- Off the quotient image of the vertical support sheet the interface is the final surface. -/
theorem interfaceInterface_eq_off_sheet (c : Cube)
    (hc : (QuotientAddGroup.mk (axisPlanePoint 2 c) : AxisSquareTorus n Θ₁ Θ₂ 2) ∉
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) ''
        (interfaceVerticalSupportSheet K A : Set Square)) :
    K.interface c = K.lower.finalSurface c := by
  rw [K.interfaceIsPatch]
  apply combineAxisDefectFamily_eq_off_support
  intro d hd hcd
  exact hc (interfaceVerticalSupportSheet_covers K A hreps d hd hcd)

end Sheet

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceVerticalSupportSheet_covers`, `_dots`, `interfaceInterface_eq_off_sheet`

Source: §3.3.3 [`sec:interface-components`] (assigned footprint of a third-stage defect: the reference faces over the two-square
neighbourhood of its support) and the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`].  Lean: `hreps` says that every face of the footprint of every
vertical defect of `K` has a quotient-equal face in the finite set `A` of box faces; for a window history it is
obtained from `interface_verticalFootprint_window` and `W ⊆ qface '' A`.  `_dots` additionally needs the embedding
`hV` of the column projection on a set `V` containing the sheet's neighbourhood and the box columns, and returns
the dot of `φ` over every column of the neighbourhood as a face of `A` itself.
-/
