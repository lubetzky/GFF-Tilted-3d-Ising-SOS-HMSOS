-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarHistoryLift
public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicLocalization
public import TiltedIsing.Impl.Sos.PlanarHistoryCopyGeometry

/-! # Localization of the two lower stages of a window history on a coordinate box

The proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (the anchoring of every
changed cube), lower stages: the two lower stages of a complete interface history whose old base
footprints lie in a window `W` of the faces of a coordinate box are localized on the box window
`planarHistory_boxWindow L U`.

This is the argument of `planarHistory_periodicHistory_localization`
(`Sos/PlanarHistoryPeriodicLocalization.lean`, the proof of Lemma 4.13 [`lem:sos-small-locality`]), whose only input from the history is
that every footprint face of every base defect is represented in a finite set `A` of reference faces
based in the box.  There the representatives come from the equality `sosEnlargedHistoryUnion = P` of
the source summand test; here they come from the window (`CompleteInterfaceHistory.FootprintsIn W`
together with `W ⊆ qface '' A`).  The proofs below are those of the SOS modules
(`PlanarHistoryPeriodicOuterSheet`, `PlanarHistoryPeriodicOuterBox`, `PlanarHistoryPeriodicIntermediateFaces`)
with the representative hypothesis in place of the summand test.

PROVEN here: `interfaceWindow_lower_localization`.  NOT here: the third stage (the interface against the
final surface).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

section WindowFootprints

variable (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
  (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
  (hK : K.FootprintsIn (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))))

include hK

/-- The outer footprint of an outer defect of a window history lies in the window (§3.3.3 [`sec:interface-components`]). -/
theorem interface_outerFootprint_window (a : HistoryOuterDefect K.lower) {q : OrientedReferenceFace}
    (hq : q ∈ historyOuterFootprint K.lower a) : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈ W := by
  let C := (historyOverlapGraph K.lower).connectedComponentMk (Sum.inl a)
  have hd := K.assignedFootprint_subset (W : Set _) hK (Sum.inl C : InterfaceBaseObject K.lower
    K.verticalDefects)
  have hmem : q ∈ interfaceBaseAssignedFootprint K.lower K.verticalDefects (Sum.inl C) := by
    change q ∈ historyFootprint K.lower C
    exact Set.mem_iUnion₂.mpr ⟨Sum.inl a, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩
  exact hd ⟨q, hmem, rfl⟩

/-- The carried footprint of an inner defect of a window history lies in the window. -/
theorem interface_carriedFootprint_window (g : HistoryInnerDefect K.lower) {q : OrientedReferenceFace}
    (hq : q ∈ historyCarriedFootprint K.lower g) : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈ W := by
  let C := (historyOverlapGraph K.lower).connectedComponentMk (Sum.inr g)
  have hd := K.assignedFootprint_subset (W : Set _) hK (Sum.inl C : InterfaceBaseObject K.lower
    K.verticalDefects)
  have hmem : q ∈ interfaceBaseAssignedFootprint K.lower K.verticalDefects (Sum.inl C) := by
    change q ∈ historyFootprint K.lower C
    exact Set.mem_iUnion₂.mpr ⟨Sum.inr g, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩
  exact hd ⟨q, hmem, rfl⟩

/-- The footprint of a third-stage defect of a window history lies in the window: the reference faces
over the two-square neighbourhood of its support (§3.3.3 [`sec:interface-components`]). -/
theorem interface_verticalFootprint_window (d : AxisTorusDefect n Θ₁ Θ₂ 2 K.lower.finalSurface)
    (hd : d ∈ K.verticalDefects) {q : OrientedReferenceFace}
    (hq : q ∈ axisReferenceFootprint 2 φ.1 (nbhd2 (axisSupportLift 2 d.support))) : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈ W := by
  have h := K.assignedFootprint_subset (W : Set _) hK (Sum.inr ⟨d, hd⟩ : InterfaceBaseObject K.lower
    K.verticalDefects)
  exact h ⟨q, hq, rfl⟩

end WindowFootprints

section Outer

/-- Outer support sheet: the box faces of normal `0` whose column is a column of an outer support. -/
def interfaceOuterSupportSheet (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (A : Finset OrientedReferenceFace) :
    Finset Square :=
  (A.filter (fun q => q.1.2 = 0 ∧ ∃ a : HistoryOuterDefect h,
    (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ a.1.support)).image
      (fun q => axisPlanePoint 0 q.1.1)

theorem interfaceOuterSupportSheet_subset_window (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (A : Finset OrientedReferenceFace) (W₁ : Finset Cube) (hAW : ∀ q ∈ A, q.1.1 ∈ W₁) :
    (interfaceOuterSupportSheet h A : Set Square) ⊆ axisPlanePoint 0 '' (W₁ : Set Cube) := by
  intro v hv
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  exact ⟨q.1.1, Finset.mem_coe.mpr (hAW q (Finset.mem_filter.mp hq).1), rfl⟩

variable (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (A : Finset OrientedReferenceFace)
  (hreps : ∀ a : HistoryOuterDefect h, ∀ q ∈ historyOuterFootprint h a, ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q)

include hreps

theorem interfaceOuterSupportSheet_covers (a : HistoryOuterDefect h) :
    (a.1.support : Set _) ⊆ (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) ''
      (interfaceOuterSupportSheet h A : Set Square) := by
  intro v hv
  induction v using Quotient.inductionOn with
  | h v =>
    let f := fun v => charge (axisDefectSupport.axisFiber 0 φ.1 v)
    have hg : AxisHeightGraph 0 φ.1 f := axisHeightGraph_of_antitone 0 φ.1 hφ.1
      ((planarHistory_reference φ hφ).ends 0)
    let q := axisColumnDot 0 v (f v)
    have hq : q ∈ historyOuterFootprint h a := axisColumnDot_mem 0 φ.1 f hg _ v
      (mem_nbhd2_of_sqStarDist_le hv (by simp [sqStarDist_eq_supDist]))
    obtain ⟨r, hr, her⟩ := hreps a q hq
    have hl := planarHistory_faceOrbit_labels n Θ₁ Θ₂ 0 r q her
    have hrn : r.1.2 = 0 := hl.1
    have hslot : (QuotientAddGroup.mk (axisPlanePoint 0 r.1.1) : AxisSquareTorus n Θ₁ Θ₂ 0) =
        QuotientAddGroup.mk v := by simpa only [q, axisColumnDot, axisColumnCube_plane] using hl.2.1
    refine ⟨axisPlanePoint 0 r.1.1, ?_, hslot⟩
    apply Finset.mem_image.mpr
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, hrn, ⟨a, ?_⟩⟩, rfl⟩
    rwa [hslot]

theorem interfaceOuterSupportSheet_dots (hA : (A : Set _) ⊆ orientedReferenceFaces φ.1)
    (V : Set Square) (hAV : ∀ q ∈ A, axisPlanePoint 0 q.1.1 ∈ V)
    (hNV : nbhd2 (interfaceOuterSupportSheet h A : Set Square) ⊆ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) V)
    (v : Square) (hv : v ∈ nbhd2 (interfaceOuterSupportSheet h A : Set Square)) :
    axisColumnDot 0 v (charge (axisDefectSupport.axisFiber 0 φ.1 v)) ∈ A := by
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
  obtain ⟨s, hs, hes⟩ := hreps a _ hq
  exact Finset.mem_coe.mp (planarHistory_normalDot_mem_of_orbitContainment 0 φ.1 f hg (A : Set _) hA V
    hAV hV v (hNV hv) ⟨s, Finset.mem_coe.mpr hs, hes⟩)

theorem interfaceIntermediate_eq_off_sheet (c : Cube)
    (hc : (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∉
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) ''
        (interfaceOuterSupportSheet h A : Set Square)) :
    h.intermediate c = φ.1 c := by
  rw [h.intermediateIsPatch]
  apply combineAxisDefectFamily_eq_off_support
  intro d hd hcd
  exact hc (interfaceOuterSupportSheet_covers h A hreps ⟨d, hd⟩ hcd)

/-- Every actual periodic intermediate change orbit lies in the physical coordinate box
(`planarHistory_periodicIntermediate_box` with representatives from a window). -/
theorem interfaceIntermediate_box (hA : (A : Set _) ⊆ orientedReferenceFaces φ.1)
    (V : Set Square) (hAV : ∀ q ∈ A, axisPlanePoint 0 q.1.1 ∈ V)
    (hNV : nbhd2 (interfaceOuterSupportSheet h A : Set Square) ⊆ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) V)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ A, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (c : Cube) (hc : h.intermediate c ≠ φ.1 c) :
    (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_cubeBox L U : Set Cube) := by
  let D := interfaceOuterSupportSheet h A
  let f := fun v => charge (axisDefectSupport.axisFiber 0 φ.1 v)
  have hg : AxisHeightGraph 0 φ.1 f := axisHeightGraph_of_antitone 0 φ.1 hφ.1
    ((planarHistory_reference φ hφ).ends 0)
  have hdots : ∀ v ∈ nbhd2 (D : Set Square), ∃ z : ℤ,
      φ.1 (z, v.1, v.2) = true ∧ φ.1 (z + 1, v.1, v.2) = false ∧
        (((z, v.1, v.2), (0 : Fin 3)), true) ∈ (A : Set _) := by
    intro v hv
    have hq := interfaceOuterSupportSheet_dots h A hreps hA V hAV hNV hV v hv
    refine ⟨f v - 1, ?_, ?_, Finset.mem_coe.mpr hq⟩
    · simpa [axisColumnCube, axisDefectSupport.axisFiberBase, setCubeCoord] using hg v (f v - 1)
    · simpa [axisColumnCube, axisDefectSupport.axisFiberBase, setCubeCoord] using hg v (f v)
  apply planarHistory_periodicOuterCylinder_box φ.1 h.intermediate hφ.1 hφ.2.1
    (planarHistory_hmsos_orders _ h.intermediateHmsos).1 D V
    (fun v hv => hNV (mem_nbhd2_of_sqStarDist_le hv (by simp [sqStarDist_eq_supDist])))
    (fun v hv w hw => hNV (carried_mem_nbhd2_of_adjacent hv hw)) hV
    (A : Set _) hdots _
    (interfaceIntermediate_eq_off_sheet h A hreps) L U hbox c hc
  intro p x
  exact ⟨tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec h.intermediatePeriodic) p x,
    tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec φ.2) p x⟩

end Outer

section Lower

/-- **The two lower stages of a window history are localized on the box window.** Fix a finite set `A` of
reference faces based in the coordinate box `[L, U]` and a window `W` of faces, each of which is the
quotient of a face of `A`.  A complete history whose old base footprints lie in `W` agrees with the
reference `φ`, at both of its lower stages, off the quotient image of the box window
`planarHistory_boxWindow L U = cubeBox (L - 1) (U + 1)` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] for the two lower stages;
`planarHistory_periodicHistory_localization` is the same statement under the SOS summand test).
PROVEN; the embedding hypothesis `hV` is the confinement embedding of the box. -/
theorem interfaceWindow_lower_localization
    (A : Finset OrientedReferenceFace) (hAφ : (A : Set OrientedReferenceFace) ⊆ orientedReferenceFaces φ.1)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ A, ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (hV : ∀ i : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (i.castAdd 1))
      (nbhd2 (axisPlanePoint (i.castAdd 1) ''
        (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube))))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWA : ∀ w ∈ W, ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = w)
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hK : K.FootprintsIn (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))) :
    ∀ c : Cube, (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_boxWindow L U : Set Cube) →
      K.lower.intermediate c = φ.1 c ∧ K.lower.finalSurface c = φ.1 c := by
  let h := K.lower
  let W₀ := planarHistory_cubeBox L U
  let W₁ := planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1)
  let N := planarHistory_faceNeighborWindow W₀
  let A₂ := planarHistory_windowFaceMask h.intermediate N
  let V₀ := nbhd2 (axisPlanePoint 0 '' (W₁ : Set Cube))
  let V₁ := nbhd2 (axisPlanePoint 1 '' (W₁ : Set Cube))
  have hW : W₀ ⊆ W₁ := planarHistory_cubeBox_subset_expanded L U
  have hN : N ⊆ W₁ := planarHistory_faceNeighborWindow_subset_box L U
  have hAW₀ (q) (hq : q ∈ A) : q.1.1 ∈ W₀ := (planarHistory_mem_cubeBox L U q.1.1).mpr (hbox q hq)
  have hAW₁ (q) (hq : q ∈ A) : q.1.1 ∈ W₁ := hW (hAW₀ q hq)
  have hrepsOut : ∀ a : HistoryOuterDefect h, ∀ q ∈ historyOuterFootprint h a,
      ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := by
    intro a q hq
    obtain ⟨r, hr, hrW⟩ := hWA _ (interface_outerFootprint_window K W hK a hq)
    exact ⟨r, hr, hrW⟩
  have hAV₀ : ∀ q ∈ A, axisPlanePoint 0 q.1.1 ∈ V₀ :=
    fun q hq => mem_nbhd2_of_sqStarDist_le (Set.mem_image_of_mem _ (Finset.mem_coe.mpr (hAW₁ q hq)))
      (by simp [sqStarDist_eq_supDist])
  have hNV₀ : nbhd2 (interfaceOuterSupportSheet h A : Set Square) ⊆ V₀ :=
    planarHistory_nbhd2_mono (interfaceOuterSupportSheet_subset_window h A W₁ hAW₁)
  have hHchanges (c) (hc : h.intermediate c ≠ φ.1 c) :
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' (W₀ : Set Cube) :=
    interfaceIntermediate_box h A hrepsOut hAφ V₀ hAV₀ hNV₀ (hV 0) L U hbox c hc
  have himages : ∀ g : HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
      ∃ r ∈ A₂, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := by
    intro g q hq
    by_cases hqφ : q ∈ orientedReferenceFaces φ.1
    · have hcar : q ∈ historyCarriedFootprint h g :=
        Set.mem_iUnion₂.mpr ⟨q, hq, Or.inl ⟨rfl, hq.1, hqφ⟩⟩
      obtain ⟨r, hr, her⟩ := hWA _ (interface_carriedFootprint_window K W hK g hcar)
      have hrH : r ∈ orientedReferenceFaces h.intermediate :=
        (planarHistory_periodicFace_orbit_iff n Θ₁ Θ₂
          (sosSmallLocality_surfaceSpin ⟨h.intermediate, h.intermediatePeriodic⟩) r q her).mpr hq.1
      exact ⟨r, (planarHistory_mem_windowFaceMask _ _ r).mpr
        ⟨Finset.mem_union_left _ (hAW₀ r hr), hrH⟩, her⟩
    · exact planarHistory_periodicNewFace_representative φ.1 ⟨h.intermediate, h.intermediatePeriodic⟩
        W₀ hHchanges q ⟨hq.1, hqφ⟩
  have hA₂ : (A₂ : Set _) ⊆ orientedReferenceFaces h.intermediate :=
    fun q hq => ((planarHistory_mem_windowFaceMask _ _ q).mp hq).2
  have hAV₁ : ∀ q ∈ A₂, axisPlanePoint 1 q.1.1 ∈ V₁ := by
    intro q hq
    exact mem_nbhd2_of_sqStarDist_le
      (Set.mem_image_of_mem _ (Finset.mem_coe.mpr (hN ((planarHistory_mem_windowFaceMask _ _ q).mp hq).1)))
      (by simp [sqStarDist_eq_supDist])
  have hD₁ : (planarHistory_periodicInnerSupportSheet h A₂ : Set Square) ⊆
      axisPlanePoint 1 '' (W₁ : Set Cube) :=
    (planarHistory_innerSupportSheet_subset_windowProjection h N).trans (Set.image_mono hN)
  have hNV₁ : nbhd2 (planarHistory_periodicInnerSupportSheet h A₂ : Set Square) ⊆ V₁ :=
    planarHistory_nbhd2_mono hD₁
  have hAbox : ∀ q ∈ A₂, ∀ j : Fin 3,
      L j - 1 ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j + 1 := by
    intro q hq
    exact (planarHistory_mem_cubeBox _ _ q.1.1).mp
      (hN ((planarHistory_mem_windowFaceMask _ _ q).mp hq).1)
  have hFchanges (c) (hc : h.finalSurface c ≠ h.intermediate c) :
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' (W₁ : Set Cube) :=
    planarHistory_periodicFinal_relative_box h A₂ hA₂ himages V₁ hAV₁ hNV₁ (hV 1)
      (fun j => L j - 1) (fun j => U j + 1) hAbox c hc
  intro c hc
  have hH : h.intermediate c = φ.1 c := by
    by_contra hn
    exact hc ((Set.image_mono hW) (hHchanges c hn))
  have hF : h.finalSurface c = h.intermediate c := by
    by_contra hn
    exact hc (hFchanges c hn)
  exact ⟨hH, hF.trans hH⟩

end Lower

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceWindow_lower_localization`

Source: `lem:interface-perturbed-anchored-lifting` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]), anchoring the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], the two lower
stages; the SOS analogue is `planarHistory_periodicHistory_localization` (the proof of Lemma 4.13 [`lem:sos-small-locality`]).
Lean: fix a finite set `A` of reference faces of `φ` based in the coordinate box `[L, U]` (`hAφ`, `hbox`), the
confinement embedding `hV` of the box (both transverse axes of the two lower stages; discharged by
`interfaceBox_transverseEmbedding`), a window `W` of faces each the quotient of a face of `A` (`hWA`), and a
complete history `K` whose old base footprints lie in `W` (`hK`; for a window history this is
`(interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).2`).  Conclusion: off the quotient image of
`planarHistory_boxWindow L U` both lower surfaces equal `φ`.  Quantifier order: faces, box, embedding, window,
history, cube.  Constants: none (the embedding is a hypothesis).  The footprint lemmas
`interface_outerFootprint_window`, `interface_carriedFootprint_window`, `interface_verticalFootprint_window` read
the footprints of the base objects off `CompleteInterfaceHistory.FootprintsIn`.
-/
