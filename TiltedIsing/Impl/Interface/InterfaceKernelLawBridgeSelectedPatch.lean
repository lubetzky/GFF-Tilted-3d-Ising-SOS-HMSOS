-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartSwap
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeAnchorPeriod

/-! # Copied columns selected on an embedded patch

For an observed component confined to an embedded chart, its selected copied
columns have planar representatives in the same chart (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- Chart injectivity replaces the stronger requirement that every support
anchor belongs to the observed component. -/
theorem interfaceCopiedFamily_selected_support_representative_of_patch
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (S : Set (QuotientHexVertex (diagonalLattice n a b))) (x : ℤ × ℤ)
    (Q : Set HexVertex)
    (hinj : Set.InjOn (quotientHex (diagonalLattice n a b)) Q)
    (hcomp : planarComponent (diagonalLattice n a b) S (blackVertex x) ⊆ Q)
    (hanchor : ∀ d ∈ H.vertical, ∀ w ∈ axisDefectSupport 2 d.1.1 H.lower.finalState.1,
      blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) w) ∈ Q)
    (e : AxisTorusDefect n a b 2 (fun c => (LocalCopy.copy _ _ (ch.W : Set Cube)
      (interfaceLocalFinal ch H hlow)).1 (QuotientAddGroup.mk c)))
    (he : e ∈ interfaceCopiedFamily ch H hlow hvert)
    (v : ℤ × ℤ) (hv : v ∈ axisSupportLift 2 e.support)
    (hvanchor : blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v) ∈
      planarComponent (diagonalLattice n a b) S (blackVertex x)) (height : ℤ) :
    ∃ d ∈ H.vertical, v ∈ axisDefectSupport 2 d.1.1 H.lower.finalState.1 ∧
      interfaceColumnTransitionDataOf (fun k => e.configuration (v.1, v.2, k)) height =
        interfaceColumnTransitionDataOf (fun k => d.1.1 (v.1, v.2, k)) height := by
  have hg : IsGraphConfiguration φ.1 := sosColumnCarrier_verticalGraph φ.1
    ((planarHistory_reference φ hφ).ends 2)
    (planarHistory_reference_orders (planarHistory_reference φ hφ)).2.2
  obtain ⟨d', hd', w, hw, hq, hr⟩ :=
    interfaceCopiedFamily_support_representative ch H hlow hvert e he v hv height
  have hp' : v - w ∈ (axisPeriodMap n a b 2).range := QuotientAddGroup.eq_iff_sub_mem.mp hq.symm
  obtain ⟨p, hp'⟩ := hp'
  have hvp : v = (w.1 + (physicalPeriods n a b p).1, w.2 + (physicalPeriods n a b p).2.1) := by
    have h1 := congrArg Prod.fst hp'
    have h2 := congrArg Prod.snd hp'
    simp only [axisPeriodMap, axisProjection, axisPlanePoint, AddMonoidHom.coe_comp,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply, Prod.fst_sub,
      Prod.snd_sub] at h1 h2
    apply Prod.ext <;> simp <;> omega
  have hwv : w = v := by
    -- The patch need not be finite; injectivity directly identifies both anchors.
    have hp : ∀ c, φ.1 (c + physicalPeriods n a b p) = φ.1 c :=
      tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec φ.2) p
    have ha := interfaceColumnAnchorSite_physicalPeriod φ.1 hg p hp w
    have heq := hinj (hcomp hvanchor) (hanchor d' hd' w hw) (by
      rw [hvp, ha, blackVertex_add_eq_translateHex]
      exact quotientHex_translateHex (show diagonalPeriods n a b p ∈ diagonalLattice n a b from ⟨p, rfl⟩) _)
    have hh := congrArg Prod.fst heq
    simp only [blackVertex] at hh
    rw [hvp, ha] at hh
    have hz : diagonalPeriods n a b p = 0 := add_left_cancel (hh.trans (add_zero _).symm)
    have hp0 : p = 0 := diagonalPeriods_injective n a b (hz.trans (map_zero _).symm)
    simpa [hp0] using hvp.symm
  subst w
  exact ⟨d', hd', hw, hr⟩

/-- The actual chart swap supplies support-anchor containment from its vertical
footprint; an embedded one-step patch confines the observed component. -/
theorem interfaceAtomChartSwap_selected_support_representative_of_patch
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {P : Set OrientedReferenceFace} {hψP : P ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ}
    {z : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (A : InterfaceAtomChartSwap ch ch' P hψP o r z z')
    (S : Set (QuotientHexVertex (diagonalLattice n a b))) (x : ℤ × ℤ)
    (Q : Set HexVertex)
    (hinj : Set.InjOn (quotientHex (diagonalLattice n a b)) Q)
    (hP : projectedFootprintTriangleSupport P ⊆ Q)
    (T : Set HexVertex) (hx : blackVertex x ∈ Q) (hT : T ⊆ Q)
    (hstar : ∀ u ∈ T, ∀ v, honeycomb.Adj u v → v ∈ Q)
    (hS : S = quotientHex (diagonalLattice n a b) '' T)
    (e : AxisTorusDefect n a b 2 (fun c => (LocalCopy.copy _ _ (ch.W : Set Cube)
      (interfaceLocalFinal ch A.history A.lowerConfined)).1 (QuotientAddGroup.mk c)))
    (he : e ∈ interfaceCopiedFamily ch A.history A.lowerConfined A.verticalConfined)
    (v : ℤ × ℤ) (hv : v ∈ axisSupportLift 2 e.support)
    (hvanchor : blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v) ∈
      planarComponent (diagonalLattice n a b) S (blackVertex x)) (height : ℤ) :
    ∃ d ∈ A.history.vertical, v ∈ axisDefectSupport 2 d.1.1 A.history.lower.finalState.1 ∧
      interfaceColumnTransitionDataOf (fun k => e.configuration (v.1, v.2, k)) height =
        interfaceColumnTransitionDataOf (fun k => d.1.1 (v.1, v.2, k)) height := by
  have hcomp : planarComponent (diagonalLattice n a b) S (blackVertex x) ⊆ Q := by
    rw [hS]
    have inT {v : HexVertex} (hv : v ∈ Q)
        (hm : v ∈ planarPreimage (diagonalLattice n a b)
          (quotientHex (diagonalLattice n a b) '' T)) : v ∈ T := by
      obtain ⟨w, hw, he⟩ := hm
      exact (hinj (hT hw) hv he) ▸ hw
    intro v hv
    have hs : blackVertex x ∈ T := inT hx hv.1
    have hp := hv.2
    have ht : v ∈ T := by
      induction hp with
      | refl => exact hs
      | @tail u v hp huv ih =>
        exact inT (hstar u (ih ⟨hv.1, hp⟩) v huv.2.2) huv.2.1
    exact hT ht
  apply interfaceCopiedFamily_selected_support_representative_of_patch ch A.history
    A.lowerConfined A.verticalConfined S x Q hinj hcomp ?_ e he v hv hvanchor height
  intro d hd w hw
  have hg : IsGraphConfiguration φ.1 := sosColumnCarrier_verticalGraph φ.1
    ((planarHistory_reference φ hφ).ends 2)
    (planarHistory_reference_orders (planarHistory_reference φ hφ)).2.2
  have hf : columnReferenceFace φ.1 w ∈ P := by
    apply A.verticalFootprint ⟨d, hd⟩
    change columnReferenceFace φ.1 w ∈ axisReferenceFootprint 2 φ.1
      (nbhd2 (axisDefectSupport 2 d.1.1 A.history.lower.finalState.1))
    have hn := mem_nbhd2_of_sqStarDist_le (x := w) hw (by simp [sqStarDist_eq_supDist])
    refine ⟨columnReferenceFace_mem φ.1 hg w, ?_, ?_⟩ <;>
      simpa [columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec] using hn
  apply hP
  refine ⟨columnReferenceFace φ.1 w, hf, Or.inl ?_⟩
  simp [columnReferenceFace, plaquetteEdge, interfaceColumnAnchorSite, diagProj, blackVertex]
  omega

end
end TiltedIsing.Impl.Interface
