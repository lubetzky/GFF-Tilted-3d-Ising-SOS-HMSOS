-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWindowLowerLocalization
public import TiltedIsing.Impl.Interface.InterfaceHistoryCopy
public import TiltedIsing.Impl.Interface.InterfaceBoxChart
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartFamilyPair
import TiltedIsing.Impl.Sos.PlanarHistoryFootprintRecovery
import TiltedIsing.Impl.Sos.PlanarHistoryAssignedGeometry

/-! # Recover literal assigned lower footprints in a window

The physical old-footprint window bounds all planar outer faces and all
inner faces common to the original reference. The creating-owner
decomposition recovers the full assigned lower footprints from those two
families (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Every lower assigned face of a copied history with footprint orbits
in the window lies in the literal planar window representatives. -/
theorem interfaceCopyHistory_lower_assigned_subset_of_window
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (L U : Fin 3 → ℤ) (w : ℝ) (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w)
    (hn : w + 14 < c * (n : ℝ))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    (F : Set OrientedReferenceFace)
    (hbox : ∀ q ∈ F, q.1.1 ∈ planarHistory_cubeBox L U)
    (hW : (W : Set _) ⊆ quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ)) :
    let ch := interfaceBoxChart n a b c hc hc1 ha hb L U w hw hn
    ∀ (hH : H.ConfinedTo ch.W),
      (interfaceCopyHistory ch H hH.1 hH.2).FootprintsIn (W : Set _) →
      ∀ d, H.lower.assignedFootprint d ⊆ F := by
  intro ch hH hwin
  let X := interfaceCopyHistory ch H hH.1 hH.2
  let h := planarHistory_localize φ ch.W hφ ⟨H.lower, hH.1⟩
  let G := planarHistory_boxCopyGeometry n a b c hc hc1 ha hb L U w hw hn
  have G₀ := planarHistory_localOuterEmbedding φ (fun j => L j - 1) (fun j => U j + 1)
    h (G.buffer_injective 0)
  have G₁ := planarHistory_localInnerEmbedding φ (fun j => L j - 1) (fun j => U j + 1)
    h (G.buffer_injective 1)
  have hFW (q : OrientedReferenceFace) (hq : q ∈ F) : q.1.1 ∈ (ch.W : Set Cube) :=
    planarHistory_cubeBox_subset_expanded L U (hbox q hq)
  have hO (d : h.OuterDefect) : h.outerFootprint d ⊆ F := by
    apply planarHistory_copyHistory_outerFootprint_recovery φ hφ (ch.W : Set Cube) ch.T
      ch.W.finite_toSet ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
      (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
      (fun j => ch.transverse_inj (j.castAdd 1)) h G₀ d F (fun q hq => G₀.copy_mem (hFW q hq))
    intro q hq
    exact hW (interface_outerFootprint_window X W hwin _ hq)
  have hI (d : h.InnerDefect) : h.innerFootprint d ∩ orientedReferenceFaces φ.1 ⊆ F := by
    apply planarHistory_copyHistory_innerCommonFootprint_recovery φ hφ (ch.W : Set Cube) ch.T
      ch.W.finite_toSet ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
      (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
      (fun j => ch.transverse_inj (j.castAdd 1)) h G₁ d F (fun q hq => G₁.copy_mem (hFW q hq))
    intro q hq
    let u := planarHistory_copyHistory_innerMembers φ hφ (ch.W : Set Cube) ch.T
      ch.W.finite_toSet ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
      (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
      (fun j => ch.transverse_inj (j.castAdd 1)) h d
    have hcar : q ∈ historyCarriedFootprint X.lower u :=
      Set.mem_iUnion₂.mpr ⟨q, hq.1, Or.inl ⟨rfl, hq.1.1, hq.2⟩⟩
    exact hW (interface_carriedFootprint_window X W hwin u hcar)
  have hass : ∀ d, h.assignedFootprint d ⊆ F := by
    intro d q hq
    have hm : q ∈ h.componentFootprint (h.overlapGraph.connectedComponentMk d) :=
      Set.mem_iUnion₂.mpr ⟨d, by simp, hq⟩
    rw [h.componentFootprint_eq_outer_union_common] at hm
    rcases hm with hm | hm
    · obtain ⟨u, _, hu⟩ := Set.mem_iUnion₂.mp hm
      exact hO u hu
    · obtain ⟨u, _, hu⟩ := Set.mem_iUnion₂.mp hm
      exact hI u hu
  have hp := planarHistory_forget_assigned_subset φ hφ ch.W h F hass
  rw [show planarHistory_forget φ ch.W hφ h = H.lower from
    planarHistory_forget_localize φ ch.W hφ ⟨H.lower, hH.1⟩] at hp
  exact hp

/-- Recover the original reference faces of every lifted vertical atom
from the physical window, using only the support image and the embedded
transverse chart. -/
theorem interfacePlanarHistoryLift_vertical_assigned_subset_of_window
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n a b φ hφ) (ch : InterfaceHistoryChart n a b)
    (hX : InterfaceHistoryLocalized X ch)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b))) (hwin : X.FootprintsIn (W : Set _))
    (F : Set OrientedReferenceFace) (hF : ∀ q ∈ F, axisPlanePoint 2 q.1.1 ∈ ch.V 2)
    (hW : (W : Set _) ⊆ quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F)
    (hbuffer : nbhd2 (axisPlanePoint 2 '' (ch.W : Set Cube)) ⊆ ch.V 2) :
    let H := interfacePlanarHistoryLift X ch hX
    ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ F := by
  intro H d
  let hV := hX.toVertical X ch
  let hS := interfaceLiftedFinal_isSosSpin X ch hX
  have hd : d.1 ∈ interfaceVerticalFamilyLift X ch.vertical hV hS := d.2
  obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hd
  let D := axisDefectSupport 2 (interfaceVerticalDefectState X ch.vertical z.1)
    (interfaceLiftedFinal X ch.vertical)
  have hD : D ⊆ axisPlanePoint 2 '' (ch.W : Set Cube) :=
    interfaceVerticalDefectState_support_subset X ch.vertical hV z
  have hper : D ⊆ axisSupportLift 2 z.1.support := by
    intro x hx
    change (QuotientAddGroup.mk x : AxisSquareTorus n a b 2) ∈ z.1.support
    rw [← interfaceVerticalDefectState_support_image X ch.vertical hV z]
    exact ⟨x, hx, rfl⟩
  have hfoot : H.assignedFootprint (.inr d) = axisReferenceFootprint 2 φ.1 (nbhd2 D) := by
    change axisReferenceFootprint 2 φ.1
      (nbhd2 (axisDefectSupport 2 d.1.1.1 (interfaceLiftedFinal X ch.vertical))) = _
    have he : d.1 = interfaceVerticalDefectLift X ch.vertical hV hS z := hz.symm
    rw [he]
    rfl
  rw [hfoot]
  apply planarHistory_face_subset_of_orbitImages n a b 2 (ch.V 2) (ch.transverse_inj 2) _ F
    (fun _ hq => hbuffer (planarHistory_nbhd2_mono hD hq.2.1)) hF
  rintro v ⟨q, hq, rfl⟩
  exact hW (interface_verticalFootprint_window X W hwin z.1 z.2
    ⟨hq.1, planarHistory_nbhd2_mono hper hq.2.1, planarHistory_nbhd2_mono hper hq.2.2⟩)

/-- Each localized isolated atom whose physical expanded footprint
lies in the window admits the actual atom pairing into the target chart.
The assigned footprints are recovered from the window and are used directly
by the chart swap. -/
theorem interfaceFamilyChartSwap_exists_of_window
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b')
    (L U : Fin 3 → ℤ) (w : ℝ) (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w)
    (hn : w + 14 < c * (n : ℝ)) (hn' : w + 14 < c * (n' : ℝ))
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    (hB : ∀ z ∈ B, interfacePerturbedExpandedPattern z ⊆ W)
    (F : Set OrientedReferenceFace) (hφF : F ⊆ orientedReferenceFaces φ.1)
    (hψF : F ⊆ orientedReferenceFaces ψ.1)
    (hbox : ∀ q ∈ F, q.1.1 ∈ planarHistory_cubeBox L U)
    (hWF : (W : Set _) ⊆ quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F)
    (o : DiagonalPoint) (r : ℝ)
    (hball : ∀ q ∈ F, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r) :
    let ch := interfaceBoxChart n a b c hc hc1 ha hb L U w hw hn
    let ch' := interfaceBoxChart n' a' b' c hc hc1 ha' hb' L U w hw hn'
    ∀ (hloc : ∀ z : ↥B, InterfaceHistoryLocalized z.1.history ch),
    let H := fun z : ↥B => interfacePlanarHistoryLift z.1.history ch (hloc z)
    ∃ (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ)) (e : ↥B ≃ ↥B'),
      ∀ z : ↥B, ∃ A : InterfaceAtomChartSwap ch ch' F hψF o r z.1 (e z).1, A.history = H z := by
  intro ch ch' hloc H
  have hwin (z : ↥B) : z.1.history.FootprintsIn (W : Set _) := by
    intro C q hq
    have hC : C = z.1.component := by
      obtain ⟨d, hd⟩ := C.exists_rep
      exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hd (z.1.everyMemberBelongs d)
    subst C
    have hold : q ∈ interfaceBudgetComponentProjectedFootprint z.1 := hq
    exact hB z.1 z.2 (interfacePerturbedExpandedPattern_contains_old z.1 hold)
  have hL (z : ↥B) : ∀ d, (H z).lower.assignedFootprint d ⊆ F := by
    let p := interfacePlanarHistoryLift_confined ch z.1.history (hloc z)
    apply interfaceCopyHistory_lower_assigned_subset_of_window
      hφ c hc hc1 ha hb L U w hw hn W F hbox hWF (H z) p
    rw [interfaceCopyHistory_lift]
    exact hwin z
  have hV (z : ↥B) : ∀ d : ↥(H z).vertical, (H z).assignedFootprint (.inr d) ⊆ F := by
    apply interfacePlanarHistoryLift_vertical_assigned_subset_of_window z.1.history ch (hloc z)
      W (hwin z) F (fun q hq => ?_) hWF (fun _ h => h)
    exact ch.squares 2 (planarHistory_cubeBox_subset_expanded L U (hbox q hq))
  exact interfaceFamilyChartSwap_exists_of_box c hc hc1 ha hb ha' hb' L U w hw hn hn'
    B F hφF hψF hbox o r hball hloc hL hV

end
end TiltedIsing.Impl.Interface
