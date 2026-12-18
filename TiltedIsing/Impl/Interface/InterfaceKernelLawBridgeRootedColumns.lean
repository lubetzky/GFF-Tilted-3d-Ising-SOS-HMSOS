-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeFaceComponent
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRootedEnlargement
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeSelectedPatch
import TiltedIsing.Impl.Interface.InterfacePlanarSwapFootprint

/-! # Third-stage records of reanchored groups

Partial kernel-law bridge for the complete groups recorded in the restricted
window (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The chart identifies the
support columns selected by the embedded component with planar representatives.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

private theorem swap_column_face
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {F : Set OrientedReferenceFace} {hF : F ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ} {z : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (S : InterfaceAtomChartSwap ch ch' F hF o r z z')
    (d : ↥S.history.vertical) (v : ℤ × ℤ)
    (hv : v ∈ axisDefectSupport 2 d.1.1.1 S.history.lower.finalState.1) :
    blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v) ∈
      projectedFootprintTriangleSupport F ∧
    interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v =
      interfaceColumnAnchorSite (TiltedIsing.columnHeight ψ.1) v := by
  have hf : columnReferenceFace φ.1 v ∈ F := by
    apply S.verticalFootprint d
    change columnReferenceFace φ.1 v ∈ axisReferenceFootprint 2 φ.1
      (nbhd2 (axisDefectSupport 2 d.1.1.1 S.history.lower.finalState.1))
    have hn := mem_nbhd2_of_sqStarDist_le (x := v) hv (by simp [sqStarDist_eq_supDist])
    refine ⟨columnReferenceFace_mem φ.1 (referenceGraph φ hφ) v, ?_, ?_⟩ <;>
      simpa [columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec] using hn
  refine ⟨⟨_, hf, Or.inl ?_⟩, ?_⟩
  · simp [columnReferenceFace, plaquetteEdge, interfaceColumnAnchorSite, diagProj, blackVertex]
    omega
  · have hh := (columnReferenceFace_mem_iff φ.1 ψ.1 (referenceGraph ψ hψ) v).mp (hF hf)
    simp [interfaceColumnAnchorSite, hh]

private theorem copied_column_record_iff
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (C : Set (QuotientHexVertex (diagonalLattice n a b))) (x : ℤ × ℤ)
    (Q : Set HexVertex) (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) Q)
    (hcomp : planarComponent (diagonalLattice n a b) C (blackVertex x) ⊆ Q)
    (hanchor : ∀ d ∈ H.vertical, ∀ w ∈ axisDefectSupport 2 d.1.1 H.lower.finalState.1,
      blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) w) ∈ Q)
    (v : ℤ × ℤ)
    (hv : blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v) ∈
      planarComponent (diagonalLattice n a b) C (blackVertex x))
    (height : ℤ) (data : InterfaceColumnTransitionData) :
    (∃ e ∈ (interfaceCopyHistory ch H hlow hvert).verticalDefects,
      v ∈ axisSupportLift 2 e.support ∧
      interfaceColumnTransitionDataOf (fun k => e.configuration (v.1, v.2, k)) height = data) ↔
    (∃ d ∈ H.vertical, v ∈ axisDefectSupport 2 d.1.1 H.lower.finalState.1 ∧
      interfaceColumnTransitionDataOf (fun k => d.1.1 (v.1, v.2, k)) height = data) := by
  constructor
  · rintro ⟨e, he, hs, hr⟩
    obtain ⟨d, hd, hs', hr'⟩ :=
      interfaceCopiedFamily_selected_support_representative_of_patch ch H hlow hvert
        C x Q hi hcomp hanchor e he v hs hv height
    exact ⟨d, hd, hs', hr'.symm.trans hr⟩
  · rintro ⟨d, hd, hs, hr⟩
    let e := interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T
      ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
      (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
      (interfaceLocalFinal_antitone ch H hlow) (interfaceLocalVerticalOf ch H hlow hvert d hd)
    have he : e ∈ interfaceCopiedFamily ch H hlow hvert := by
      apply (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
        ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
        (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
        (interfaceLocalVerticalFamily ch H hlow hvert) e).mpr
      exact ⟨_, (mem_interfaceLocalVerticalFamily ch H hlow hvert _).mpr ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨e, he, ?_,
      (interfaceCopyVerticalDefect_transitionData_of_support ch H hlow hvert d hd v hs height).trans hr⟩
    change (QuotientAddGroup.mk v : AxisSquareTorus n a b 2) ∈ e.support
    rw [show e = _ from rfl, interfaceCopyVerticalDefect_support]
    exact ⟨v, hs, rfl⟩

/-- The two actual copied atoms give the same selected vertical records on
the common embedded component, using the same column and height coordinates. -/
theorem interfaceAtomChartSwap_selected_record_iff_of_component
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {F : Set OrientedReferenceFace} {hF : F ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ} {z : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (S : InterfaceAtomChartSwap ch ch' F hF o r z z')
    (C : Set (QuotientHexVertex (diagonalLattice n a b)))
    (C' : Set (QuotientHexVertex (diagonalLattice n' a' b')))
    (x : ℤ × ℤ) (Q : Set HexVertex)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) Q)
    (hi' : Set.InjOn (quotientHex (diagonalLattice n' a' b')) Q)
    (hFQ : projectedFootprintTriangleSupport F ⊆ Q)
    (hc : planarComponent (diagonalLattice n a b) C (blackVertex x) =
      planarComponent (diagonalLattice n' a' b') C' (blackVertex x))
    (hcomp : planarComponent (diagonalLattice n a b) C (blackVertex x) ⊆ Q)
    (v : ℤ × ℤ) (height : ℤ) (data : InterfaceColumnTransitionData) :
    (blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v) ∈
        planarComponent (diagonalLattice n a b) C (blackVertex x) ∧
      ∃ e ∈ z.history.verticalDefects, v ∈ axisSupportLift 2 e.support ∧
        interfaceColumnTransitionDataOf (fun k => e.configuration (v.1, v.2, k)) height = data) ↔
    (blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight ψ.1) v) ∈
        planarComponent (diagonalLattice n' a' b') C' (blackVertex x) ∧
      ∃ e ∈ z'.history.verticalDefects, v ∈ axisSupportLift 2 e.support ∧
        interfaceColumnTransitionDataOf (fun k => e.configuration (v.1, v.2, k)) height = data) := by
  let H' := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ)
    S.history F S.lowerFootprint hF S.verticalFootprint
  let f : ↥S.history.vertical ≃ ↥H'.vertical :=
    interfacePlanarSwap_verticalEquiv S.history F S.lowerFootprint hF S.verticalFootprint
  have hs (d : ↥S.history.vertical) :
      axisDefectSupport 2 (f d).1.1.1 H'.lower.finalState.1 =
        axisDefectSupport 2 d.1.1.1 S.history.lower.finalState.1 :=
    interfacePlanarSwap_defect_support S.history F S.lowerFootprint hF d (S.verticalFootprint d)
  have hr (d : ↥S.history.vertical)
      (hv : v ∈ axisDefectSupport 2 d.1.1.1 S.history.lower.finalState.1) :
      interfaceColumnTransitionDataOf (fun k => (f d).1.1.1 (v.1, v.2, k)) height =
        interfaceColumnTransitionDataOf (fun k => d.1.1.1 (v.1, v.2, k)) height :=
    interfacePlanarSwap_defect_transitionData_of_support S.history F S.lowerFootprint hF
      d (S.verticalFootprint d) v hv height
  have hleft (w) (hw : blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) w) ∈
      planarComponent (diagonalLattice n a b) C (blackVertex x)) :=
    copied_column_record_iff ch S.history S.lowerConfined S.verticalConfined C x Q hi hcomp
      (fun d hd u hu => hFQ (swap_column_face S ⟨d, hd⟩ u hu).1) w hw height data
  have hright (w) (hw : blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight ψ.1) w) ∈
      planarComponent (diagonalLattice n' a' b') C' (blackVertex x)) :=
    copied_column_record_iff ch' H' S.lowerConfined' S.verticalConfined' C' x Q hi'
      (hc ▸ hcomp) (by
        intro d hd u hu
        obtain ⟨s, he⟩ := f.surjective ⟨d, hd⟩
        have hu' : u ∈ axisDefectSupport 2 s.1.1.1 S.history.lower.finalState.1 := by
          rw [← hs s, he]
          exact hu
        obtain ⟨hb, h⟩ := swap_column_face S s u hu'
        rw [← h]
        exact hFQ hb) w hw height data
  rw [S.leftCopy, S.rightCopy]
  constructor
  · rintro ⟨hv, he⟩
    obtain ⟨d, hd, hsup, hrec⟩ := (hleft v hv).mp he
    let s : ↥S.history.vertical := ⟨d, hd⟩
    have hv' : blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight ψ.1) v) ∈
        planarComponent (diagonalLattice n' a' b') C' (blackVertex x) := by
      rw [← (swap_column_face S s v hsup).2, ← hc]
      exact hv
    exact ⟨hv', (hright v hv').mpr ⟨(f s).1, (f s).2, (hs s).symm ▸ hsup, (hr s hsup).trans hrec⟩⟩
  · rintro ⟨hv, he⟩
    obtain ⟨d, hd, hsup, hrec⟩ := (hright v hv).mp he
    obtain ⟨s, heq⟩ := f.surjective ⟨d, hd⟩
    have hsup' : v ∈ axisDefectSupport 2 s.1.1.1 S.history.lower.finalState.1 := by
      rw [← hs s, heq]
      exact hsup
    have hv' : blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v) ∈
        planarComponent (diagonalLattice n a b) C (blackVertex x) := by
      rw [(swap_column_face S s v hsup').2, hc]
      exact hv
    exact ⟨hv', (hleft v hv').mpr ⟨s.1, s.2, hsup', (hr s hsup').symm.trans (by
      rw [heq]
      exact hrec)⟩⟩

end
end TiltedIsing.Impl.Interface
