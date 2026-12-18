-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartVerticalFootprint
import TiltedIsing.Impl.Sos.PlanarHistoryCarrierTests
import TiltedIsing.Impl.Sos.PlanarHistoryCarrierInverse
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicCarrierOrbits

/-! # Preservation of the actual base overlap graph on a history chart

The same chart carries the lower components and the vertical defects.
An embedded common footprint makes their overlap test equivalent before
and after copying (§3.3.3 [`sec:interface-components`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem chartCopier_verticalEquiv
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c) :
    ∃ e : ↥H.vertical ≃ ↥(interfaceCopyHistory ch H hlow hvert).verticalDefects,
      ∀ d, (e d).1.support = (QuotientAddGroup.mk : Square → VSlot n a b) ''
        axisDefectSupport 2 d.1.1.1 H.lower.finalState.1 := by
  let localize := fun d : ↥H.vertical => interfaceLocalVerticalOf ch H hlow hvert d.1 d.2
  let copy := interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
    ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
    (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
  have hmem (d : ↥H.vertical) : copy (localize d) ∈ (interfaceCopyHistory ch H hlow hvert).verticalDefects :=
    (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
      ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
      (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
      (interfaceLocalVerticalFamily ch H hlow hvert) _).mpr
      ⟨localize d, (mem_interfaceLocalVerticalFamily ch H hlow hvert _).mpr ⟨d.1, d.2, rfl⟩, rfl⟩
  let f (d : ↥H.vertical) : ↥(interfaceCopyHistory ch H hlow hvert).verticalDefects :=
    ⟨copy (localize d), hmem d⟩
  have hinj : Function.Injective copy := interfaceCopyVerticalDefect_injective
    φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2)
    (ch.squares 2) (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
    (interfaceLocalFinal_antitone ch H hlow)
  have hf : Function.Bijective f := by
    constructor
    · intro d e he
      have h := hinj (congrArg Subtype.val he)
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun a : InterfaceLocalVerticalDefect φ (ch.W : Set Cube) (interfaceLocalFinal ch H hlow) =>
        a.1.1) h
    · intro d
      obtain ⟨v, hv, hd⟩ := (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T
        ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2)
        (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
        (interfaceLocalVerticalFamily ch H hlow hvert) d.1).mp d.2
      obtain ⟨e, he, rfl⟩ := (mem_interfaceLocalVerticalFamily ch H hlow hvert v).mp hv
      exact ⟨⟨e, he⟩, Subtype.ext hd⟩
  refine ⟨Equiv.ofBijective f hf, fun d => ?_⟩
  exact interfaceCopyVerticalDefect_support φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
    ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
    (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow) (localize d)

private theorem chartBaseAssignedFootprint_orbit_iff
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n a b φ hφ)
    (d : InterfaceBaseObject X.lower X.verticalDefects) (q s : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) s) :
    q ∈ interfaceBaseAssignedFootprint X.lower X.verticalDefects d ↔
      s ∈ interfaceBaseAssignedFootprint X.lower X.verticalDefects d := by
  cases d with
  | inl C =>
    change (q ∈ ⋃ d ∈ C.supp, historyAssignedFootprint X.lower d) ↔
      (s ∈ ⋃ d ∈ C.supp, historyAssignedFootprint X.lower d)
    simp only [Set.mem_iUnion, exists_prop]
    constructor <;> rintro ⟨d, hd, hv⟩
    · exact ⟨d, hd, (planarHistory_historyAssignedFootprint_orbit_iff X.lower d q s he).mp hv⟩
    · exact ⟨d, hd, (planarHistory_historyAssignedFootprint_orbit_iff X.lower d q s he).mpr hv⟩
  | inr d =>
    obtain ⟨p, rfl⟩ := planarHistory_faceOrbit_eq_period n a b q s he
    exact planarHistory_periodicFootprint_period n a b 2
      (sosSmallLocality_surfaceSpin φ) d.1.support p s

/-- Copying an embedded planar history preserves its complete three-stage
overlap graph and the quotient images of its actual assigned footprints. -/
theorem interfaceCopyHistory_baseGraphIso_of_chart
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (hb : ∀ e : ↥H.vertical, ∀ x ∈ nbhd2 (axisDefectSupport 2 e.1.1.1 H.lower.finalState.1),
      x ∈ ch.V 2 ∧ ∀ j : Fin 2, verticalNeighbor x j ∈ ch.V 2)
    (hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b))
      (⋃ d, H.assignedFootprint d)) :
    let h := planarHistory_localize φ ch.W hφ ⟨H.lower, hlow⟩
    ∀ (_G₀ : PlanarHistoryFootprintEmbedding n a b 0 (ch.W : Set Cube) h.OuterDefect
        (fun d => axisDefectSupport 0 d.1.1.1 φ.1))
      (_G₁ : PlanarHistoryFootprintEmbedding n a b 1 (ch.W : Set Cube) h.InnerDefect
        (fun d => axisDefectSupport 1 d.1.1.1 h.intermediate.1))
      (_hfaces : ∀ d, ∀ q ∈ h.innerFootprint d, q.1.1 ∈ ch.T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ ch.T)
      (_hij : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) h.footprint),
      let X := interfaceCopyHistory ch H hlow hvert
      ∃ g : H.overlapGraph ≃g interfaceBaseOverlapGraph X.lower X.verticalDefects,
        ∀ d, quotientOrientedFace (tiltedTorusQuotientCarrier n a b) ''
            interfaceBaseAssignedFootprint X.lower X.verticalDefects (g d) =
          quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' H.assignedFootprint d := by
  intro h G₀ G₁ hfaces hij X
  let qFace := quotientOrientedFace (tiltedTorusQuotientCarrier n a b)
  obtain ⟨v, hv⟩ := chartCopier_verticalEquiv ch H hlow hvert
  have hL : ∃ e : h.overlapGraph.ConnectedComponent ≃ H.lower.overlapGraph.ConnectedComponent,
      ∀ C, H.lower.componentFootprint (e C) = h.componentFootprint C := by
    have he : planarHistory_forget φ ch.W hφ h = H.lower :=
      planarHistory_forget_localize φ ch.W hφ ⟨H.lower, hlow⟩
    generalize H.lower = F at he ⊢
    cases he
    exact ⟨(planarHistory_forgetGraphIso φ ch.W hφ h).connectedComponentEquiv,
      planarHistory_forget_componentFootprint φ ch.W hφ h⟩
  obtain ⟨e, he⟩ := hL
  let u := (planarHistory_copyHistory_graphIso_of_embedding φ hφ (ch.W : Set Cube) ch.T
    ch.W.finite_toSet ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
    (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
    (fun j => ch.transverse_inj (j.castAdd 1)) h G₀ G₁ hfaces hij).connectedComponentEquiv
  let g : H.BaseObject ≃ InterfaceBaseObject X.lower X.verticalDefects :=
    Equiv.sumCongr (e.symm.trans u) v
  have hfoot (d : H.BaseObject) :
      qFace '' interfaceBaseAssignedFootprint X.lower X.verticalDefects (g d) =
        qFace '' H.assignedFootprint d := by
    cases d with
    | inl C =>
      have hc := planarHistory_copyHistory_component_orbits_of_embedding φ hφ (ch.W : Set Cube)
        ch.T ch.W.finite_toSet ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
        (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
        (fun j => ch.transverse_inj (j.castAdd 1)) h G₀ G₁ hfaces hij (e.symm C)
      change qFace '' historyFootprint X.lower (u (e.symm C)) = qFace '' H.lower.componentFootprint C
      rw [show h.componentFootprint (e.symm C) = H.lower.componentFootprint C from
        (he (e.symm C)).symm.trans (congrArg H.lower.componentFootprint (e.apply_symm_apply C))] at hc
      exact hc
    | inr d =>
      exact verticalFootprint_orbits_of_embedded_support hφ (v d).1
        (X.verticalNonempty (v d).1 (v d).2) _ (ch.V 2) (hv d) (ch.transverse_inj 2) (hb d)
  let iso : H.overlapGraph ≃g interfaceBaseOverlapGraph X.lower X.verticalDefects :=
    { toEquiv := g, map_rel_iff' := by
        intro d e
        change (g d ≠ g e ∧
          (interfaceBaseAssignedFootprint X.lower X.verticalDefects (g d) ∩
            interfaceBaseAssignedFootprint X.lower X.verticalDefects (g e)).Nonempty) ↔
          d ≠ e ∧ (H.assignedFootprint d ∩ H.assignedFootprint e).Nonempty
        rw [g.injective.ne_iff]
        apply and_congr_right
        intro _
        constructor
        · rintro ⟨x, hx, hy⟩
          have ha : qFace x ∈ qFace '' H.assignedFootprint d := by
            rw [← hfoot d]
            exact ⟨x, hx, rfl⟩
          have hb : qFace x ∈ qFace '' H.assignedFootprint e := by
            rw [← hfoot e]
            exact ⟨x, hy, rfl⟩
          obtain ⟨p, hp, he⟩ := ha
          obtain ⟨q, hq, he'⟩ := hb
          have hpq := hinj (Set.mem_iUnion.mpr ⟨d, hp⟩) (Set.mem_iUnion.mpr ⟨e, hq⟩)
            (he.trans he'.symm)
          exact ⟨p, hp, hpq.symm ▸ hq⟩
        · rintro ⟨x, hx, hy⟩
          have ha : qFace x ∈ qFace '' interfaceBaseAssignedFootprint X.lower X.verticalDefects (g d) := by
            rw [hfoot d]
            exact ⟨x, hx, rfl⟩
          have hb : qFace x ∈ qFace '' interfaceBaseAssignedFootprint X.lower X.verticalDefects (g e) := by
            rw [hfoot e]
            exact ⟨x, hy, rfl⟩
          obtain ⟨p, hp, he⟩ := ha
          obtain ⟨q, hq, he'⟩ := hb
          exact ⟨p, hp, (chartBaseAssignedFootprint_orbit_iff X (g e) p q (he.trans he'.symm)).mpr hq⟩ }
  exact ⟨iso, hfoot⟩

end
end TiltedIsing.Impl.Interface
