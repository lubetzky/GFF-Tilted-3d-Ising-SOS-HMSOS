-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeCopiedIdentity
public import TiltedIsing.Impl.Interface.InterfacePlanarSwapInvariants

/-! # Vertical column records under the planar reference swap

A supported vertical fiber is copied unchanged when its reference is rebased
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- The planar swap preserves the full transition record on each support fiber. -/
theorem interfacePlanarSwap_defect_transitionData_of_support
    {φ ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (d : ↥H.vertical) (hd : H.assignedFootprint (.inr d) ⊆ P)
    (v : ℤ × ℤ) (hv : v ∈ axisDefectSupport 2 d.1.1.1 H.lower.finalState.1)
    (height : ℤ) :
    interfaceColumnTransitionDataOf
      (fun k => (interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d hd).1.1
        (v.1, v.2, k)) height =
      interfaceColumnTransitionDataOf (fun k => d.1.1.1 (v.1, v.2, k)) height := by
  congr 1
  funext k
  change planarHistory_rebaseSpin 2 d.1.1.1 H.lower.finalState.1
    (H.lower.rebaseFinal ψ) (v.1, v.2, k) = _
  simp [planarHistory_rebaseSpin, axisPlanePoint, hv]

/-- A copied support column has the record of its uniquely identified
planar defect after the common-footprint reference swap. -/
theorem interfaceCopiedFamily_support_swap_record
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PlanarFootprintReference} (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (P : Set OrientedReferenceFace) (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (e : AxisTorusDefect n a b 2 (fun c => (LocalCopy.copy _ _ (ch.W : Set Cube)
      (interfaceLocalFinal ch H hlow)).1 (QuotientAddGroup.mk c)))
    (he : e ∈ interfaceCopiedFamily ch H hlow hvert)
    (v : ℤ × ℤ) (hv : v ∈ axisSupportLift 2 e.support) (height : ℤ) :
    ∃ d : ↥H.vertical, ∃ w ∈ axisDefectSupport 2 d.1.1.1 H.lower.finalState.1,
      (QuotientAddGroup.mk w : AxisSquareTorus n a b 2) = QuotientAddGroup.mk v ∧
      interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T
        ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
        (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
        (interfaceLocalFinal_antitone ch H hlow)
        (interfaceLocalVerticalOf ch H hlow hvert d.1 d.2) = e ∧
      interfaceColumnTransitionDataOf (fun k => e.configuration (w.1, w.2, k)) height =
      interfaceColumnTransitionDataOf
        (fun k => (interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d (hD d)).1.1
          (w.1, w.2, k)) height := by
  obtain ⟨d, ⟨heq, w, hw, hwv, hrecord⟩, _⟩ :=
    interfaceCopiedFamily_support_unique_preimage_record ch H hlow hvert e he v hv height
  exact ⟨d, w, hw, hwv, heq,
    hrecord.trans (interfacePlanarSwap_defect_transitionData_of_support H P hP hψP d (hD d)
      w hw height).symm⟩

/-- The copied column and the swapped planar column have the same
reference-relative record at corresponding period representatives. -/
theorem interfaceCopiedFamily_support_swap_relative
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PlanarFootprintReference} (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (P : Set OrientedReferenceFace) (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (e : AxisTorusDefect n a b 2 (fun c => (LocalCopy.copy _ _ (ch.W : Set Cube)
      (interfaceLocalFinal ch H hlow)).1 (QuotientAddGroup.mk c)))
    (he : e ∈ interfaceCopiedFamily ch H hlow hvert)
    (v : ℤ × ℤ) (hv : v ∈ axisSupportLift 2 e.support)
    (ref : Cube → Bool) (x : ℤ × ℤ)
    (href : ∀ q c, ref (c + physicalPeriods n a b q) = ref c)
    (hne : (referenceOccupiedParams ref x).Nonempty)
    (hbdd : BddAbove (referenceOccupiedParams ref x)) :
    ∃ d : ↥H.vertical, ∃ w ∈ axisDefectSupport 2 d.1.1.1 H.lower.finalState.1,
      ∃ q : ℤ × ℤ,
        interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T
          ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
          (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
          (interfaceLocalFinal_antitone ch H hlow)
          (interfaceLocalVerticalOf ch H hlow hvert d.1 d.2) = e ∧
        let t := physicalPeriods n a b q
        let c := referenceCube ref x
        let c' := referenceCube ref (x + diagProj t)
        (v - (c'.1, c'.2.1),
          interfaceColumnTransitionDataOf (fun k => e.configuration (v.1, v.2, k)) c'.2.2) =
        (w - (c.1, c.2.1), interfaceColumnTransitionDataOf
          (fun k => (interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d (hD d)).1.1
            (w.1, w.2, k)) c.2.2) := by
  obtain ⟨d, w, hw, hwv, heq, hrecord⟩ :=
    interfaceCopiedFamily_support_swap_record ch H hlow hvert P hP hψP hD e he v hv
      (referenceCube ref x).2.2
  have hp : v - w ∈ (axisPeriodMap n a b 2).range :=
    QuotientAddGroup.eq_iff_sub_mem.mp hwv.symm
  obtain ⟨q, hq⟩ := hp
  have hvq : v = (w.1 + (physicalPeriods n a b q).1,
      w.2 + (physicalPeriods n a b q).2.1) := by
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    simp only [axisPeriodMap, axisProjection, axisPlanePoint, AddMonoidHom.coe_comp,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply, Prod.fst_sub,
      Prod.snd_sub] at h1 h2
    apply Prod.ext <;> simp <;> omega
  refine ⟨d, w, hw, q, heq, ?_⟩
  dsimp only
  rw [referenceCube_add_period ref _ (href q) x hne hbdd, hvq]
  apply Prod.ext
  · apply Prod.ext <;> simp
  · exact (interfaceGroupThirdStageColumn_physicalPeriod e w (referenceCube ref x).2.2 q).trans hrecord

end
end TiltedIsing.Impl.Interface
