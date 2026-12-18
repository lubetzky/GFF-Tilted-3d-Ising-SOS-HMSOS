-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstFootprintTranslation
import TiltedIsing.Impl.Lozenge.GeometryLatticePreimages
import TiltedIsing.Impl.Tetris.SortingPeriodic
import TiltedIsing.Impl.Interface.InterfacePerturbedCylAxisStage
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback

/-! # Translation of the actual vertical defect and its lift-first collar -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.Lozenge
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (i : Fin 3)

private theorem supportAdj_add (d : Square) {x y : CylAxisSquareTorus P i}
    (h : CylAxisQuotientSqStarAdj P i x y) :
    CylAxisQuotientSqStarAdj P i (x + QuotientAddGroup.mk d) (y + QuotientAddGroup.mk d) := by
  obtain ⟨p, q, hp, hq, h⟩ := h
  exact ⟨p + d, q + d, by rw [QuotientAddGroup.mk_add, hp],
    by rw [QuotientAddGroup.mk_add, hq], sqStarAdj_translate h d⟩

private theorem supportConnected_shift (D : Set (CylAxisSquareTorus P i))
    (d : Square) (h : CylAxisQuotientSqStarConnected P i D) :
    CylAxisQuotientSqStarConnected P i {x | x - QuotientAddGroup.mk d ∈ D} := by
  intro x y hx hy
  let z : CylAxisSquareTorus P i := QuotientAddGroup.mk d
  have aux := (h (x - z) (y - z) hx hy).lift (fun q => q + z)
    (p := fun a b => a ∈ {r | r - z ∈ D} ∧ b ∈ {r | r - z ∈ D} ∧
      CylAxisQuotientSqStarAdj P i a b)
    (fun a b hab => ⟨by change a + z - z ∈ D; simpa only [add_sub_cancel_right] using hab.1,
      by change b + z - z ∈ D; simpa only [add_sub_cancel_right] using hab.2.1, supportAdj_add P i d hab.2.2⟩)
  simpa only [Function.onFun, sub_add_cancel] using aux

/-- Spatial translation preserves the periodic interface and its vertical no-bubble test. -/
theorem auxiliaryLiftFirst_cylInterface_translate (u : Cube) {σ : Cube → Bool} (hσ : CylInterface P σ) :
    CylInterface P (physicalInterfaceCubeTranslate u σ) := by
  have hu : physicalInterfaceCubeTranslate u σ = latticeShiftSpin (-u) σ := by
    funext c
    change σ (c - u) = σ (c + -u)
    rw [sub_eq_add_neg]
  rw [hu]
  refine ⟨?_, latticeShiftSpin_noBubble (-u) σ hσ.2⟩
  intro t c
  change σ (c + P t + -u) = σ (c + -u)
  rw [add_right_comm c (P t), hσ.1 t (c + -u)]

/-- Translation of an individual cylinder defect with ends in its sorting direction. -/
def auxiliaryLiftFirst_cylAxisDefect_translate_of_ends {φ : Cube → Bool} (u : Cube)
    (d : CylAxisDefect P i φ) (ends : HasFiberEnds i d.configuration) :
    CylAxisDefect P i (physicalInterfaceCubeTranslate u φ) where
  configuration := physicalInterfaceCubeTranslate u d.configuration
  support := {x | x - QuotientAddGroup.mk (axisPlanePoint i u) ∈ d.support}
  periodicBubbleFree := auxiliaryLiftFirst_cylInterface_translate P u d.periodicBubbleFree
  tetrisImage := by
    funext c
    have h := tetris_translate i d.configuration ends (-u) c
    change tetris i (fun x => d.configuration (x - u)) c = φ (c - u)
    simpa only [← sub_eq_add_neg, d.tetrisImage] using h
  supportLiftEq := by
    ext x
    rw [mem_axisDefectSupport_interfaceTranslate, d.supportLiftEq]
    simp only [cylAxisSupportLift, Set.mem_preimage, Set.mem_ofPred_eq, QuotientAddGroup.mk_sub]
  connected := by exact supportConnected_shift P i d.support (axisPlanePoint i u) d.connected

-- Statement (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Definition 4.3 [`def:rg-admissible`]).
-- The translated vertical defect is an actual cylinder defect over the
-- translated reference. Its support and complete lift-first face window
-- are the translated originals.
theorem auxiliaryLiftFirst_verticalDefect_translate {φ : Cube → Bool} (u : Cube)
    (d : CylAxisDefect P 2 φ) :
    ∃ d' : CylAxisDefect P 2 (physicalInterfaceCubeTranslate u φ),
      d'.configuration = physicalInterfaceCubeTranslate u d.configuration ∧
      d'.support = {x | x - QuotientAddGroup.mk (axisPlanePoint 2 u) ∈ d.support} ∧
      ∀ q, orientedFaceShift u q ∈
        cylLiftFirstFaces P 2 (physicalInterfaceCubeTranslate u φ) d'.support ↔
          q ∈ cylLiftFirstFaces P 2 φ d.support := by
  have ends : HasFiberEnds 2 d.configuration := by
    intro c
    exact d.periodicBubbleFree.2.1 (c.1, c.2.1)
  exact ⟨auxiliaryLiftFirst_cylAxisDefect_translate_of_ends P 2 u d ends, rfl, rfl,
    cylLiftFirstFaces_spatialTranslate P 2 φ u d.support⟩

/-- The first-exit test in the sorting frame is preserved by spatial translation. -/
theorem auxiliaryLiftFirst_rotatedNoBubble_translate {σ : Cube → Bool} (u : Cube)
    (h : PlaneNoBubble (axisRotatedConfig i σ)) :
    PlaneNoBubble (axisRotatedConfig i (physicalInterfaceCubeTranslate u σ)) := by
  have he : axisRotatedConfig i (physicalInterfaceCubeTranslate u σ) =
      latticeShiftSpin (-axisRotateCube i u) (axisRotatedConfig i σ) := by
    funext c
    change σ (axisUnrotateCube i c - u) = σ (axisUnrotateCube i (c + -axisRotateCube i u))
    have hsub : c + -axisRotateCube i u = c - axisRotateCube i u := (sub_eq_add_neg _ _).symm
    rw [hsub]
    have hsplit : c - axisRotateCube i u + axisRotateCube i u = c := sub_add_cancel _ _
    have he' := congrArg (axisUnrotateCube i) hsplit
    rw [axisUnrotateCube_add, axisUnrotateCube_axisRotateCube] at he'
    rw [← he', add_sub_cancel_right]
  rw [he]
  exact latticeShiftSpin_noBubble _ _ h

private theorem fiberEnds_of_rotatedNoBubble {σ : Cube → Bool}
    (h : PlaneNoBubble (axisRotatedConfig i σ)) : HasFiberEnds i σ := by
  intro c
  rw [fiber_eq_sortingFiberBase σ c, ← axisRotatedConfig_column]
  exact h.1 (axisPlanePoint i c)

section Family

open scoped Classical

variable {φ : Cube → Bool} (u : Cube)
  {F : Finset (CylAxisDefect P i φ)}

/-- Translation of the finitely many defects in one sorting step. -/
def auxiliaryLiftFirst_translateDefectFamily
    (h : ∀ d ∈ F, PlaneNoBubble (axisRotatedConfig i d.configuration)) :
    Finset (CylAxisDefect P i (physicalInterfaceCubeTranslate u φ)) :=
  F.attach.image fun d =>
    auxiliaryLiftFirst_cylAxisDefect_translate_of_ends P i u d.1 (by exact fiberEnds_of_rotatedNoBubble i (h d.1 d.2))

/-- Each translated defect has precisely the shifted configuration and support. -/
theorem auxiliaryLiftFirst_mem_translateDefectFamily
    (h : ∀ d ∈ F, PlaneNoBubble (axisRotatedConfig i d.configuration))
    (d' : CylAxisDefect P i (physicalInterfaceCubeTranslate u φ)) :
    d' ∈ auxiliaryLiftFirst_translateDefectFamily P i u h ↔
      ∃ d ∈ F,
        d'.configuration = physicalInterfaceCubeTranslate u d.configuration ∧
        d'.support = {x | x - QuotientAddGroup.mk (axisPlanePoint i u) ∈ d.support} := by
  unfold auxiliaryLiftFirst_translateDefectFamily
  constructor
  · intro hd
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨d.1, d.2, rfl, rfl⟩
  · rintro ⟨d, hd, hc, hs⟩
    exact Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, by
      apply CylAxisDefect.ext_of_configuration_support
      · exact hc.symm
      · exact hs.symm⟩

/-- Translation preserves the support and first-exit requirements of an actual family. -/
theorem auxiliaryLiftFirst_translateDefectFamily_valid
    (h : ∀ d ∈ F, PlaneNoBubble (axisRotatedConfig i d.configuration))
    (hne : ∀ d ∈ F, d.support.Nonempty)
    (hsep : CylAxisDefectFamilySeparated F) :
    (∀ d' ∈ auxiliaryLiftFirst_translateDefectFamily P i u h,
      d'.support.Nonempty ∧ PlaneNoBubble (axisRotatedConfig i d'.configuration)) ∧
    CylAxisDefectFamilySeparated (auxiliaryLiftFirst_translateDefectFamily P i u h) := by
  constructor
  · intro d' hd'
    obtain ⟨d, hd, hc, hs⟩ :=
      (auxiliaryLiftFirst_mem_translateDefectFamily P i u h d').mp hd'
    obtain ⟨x, hx⟩ := hne d hd
    exact ⟨⟨x + QuotientAddGroup.mk (axisPlanePoint i u), by
      rw [hs]; simpa only [Set.mem_ofPred_eq, add_sub_cancel_right] using hx⟩,
      hc ▸ auxiliaryLiftFirst_rotatedNoBubble_translate i u (h d hd)⟩
  · intro d' hd' e' he' hne' x hx y hy hxy
    obtain ⟨d, hd, hdc, hds⟩ :=
      (auxiliaryLiftFirst_mem_translateDefectFamily P i u h d').mp hd'
    obtain ⟨e, he, hec, hes⟩ :=
      (auxiliaryLiftFirst_mem_translateDefectFamily P i u h e').mp he'
    have hde : d ≠ e := by
      rintro rfl
      exact hne' (CylAxisDefect.ext_of_configuration_support (hdc.trans hec.symm)
        (hds.trans hes.symm))
    rw [hds] at hx
    rw [hes] at hy
    apply hsep d hd e he hde _ hx _ hy
    rcases hxy with rfl | ha
    · exact Or.inl rfl
    · right
      have h := supportAdj_add P i (-axisPlanePoint i u) ha
      simpa only [QuotientAddGroup.mk_neg, ← sub_eq_add_neg] using h

/-- Combining translated defects gives the literal translate of the combined spin configuration. -/
theorem auxiliaryLiftFirst_translateDefectFamily_patch
    (h : ∀ d ∈ F, PlaneNoBubble (axisRotatedConfig i d.configuration))
    (hsep : CylAxisDefectFamilySeparated F)
    (hsep' : CylAxisDefectFamilySeparated (auxiliaryLiftFirst_translateDefectFamily P i u h)) :
    combineCylAxisDefectFamily P i (physicalInterfaceCubeTranslate u φ)
        (auxiliaryLiftFirst_translateDefectFamily P i u h) hsep' =
      physicalInterfaceCubeTranslate u (combineCylAxisDefectFamily P i φ F hsep) := by
  funext c
  have hp : axisPlanePoint i (c - u) = axisPlanePoint i c - axisPlanePoint i u :=
    map_sub (axisProjection i) c u
  have read (d' : CylAxisDefect P i (physicalInterfaceCubeTranslate u φ))
      (d : CylAxisDefect P i φ)
      (hs : d'.support = {x | x - QuotientAddGroup.mk (axisPlanePoint i u) ∈ d.support}) :
      axisPlanePoint i c ∈ cylAxisSupportLift P i d'.support ↔
        axisPlanePoint i (c - u) ∈ cylAxisSupportLift P i d.support := by
    change QuotientAddGroup.mk (axisPlanePoint i c) ∈ d'.support ↔
      QuotientAddGroup.mk (axisPlanePoint i (c - u)) ∈ d.support
    rw [hs, hp, QuotientAddGroup.mk_sub]
    rfl
  change _ = combineCylAxisDefectFamily P i φ F hsep (c - u)
  by_cases hh : ∃ d ∈ F, axisPlanePoint i (c - u) ∈ cylAxisSupportLift P i d.support
  · obtain ⟨d, hd, hc⟩ := hh
    let d' := auxiliaryLiftFirst_cylAxisDefect_translate_of_ends P i u d (fiberEnds_of_rotatedNoBubble i (h d hd))
    have hd' : d' ∈ auxiliaryLiftFirst_translateDefectFamily P i u h :=
      (auxiliaryLiftFirst_mem_translateDefectFamily P i u h d').mpr ⟨d, hd, rfl, rfl⟩
    rw [combineCylAxisDefectFamily_eq_on_support _ hsep' d' hd' c ((read d' d rfl).mpr hc),
      combineCylAxisDefectFamily_eq_on_support F hsep d hd (c - u) hc]
    rfl
  · rw [combineCylAxisDefectFamily_eq_off_support F hsep _ (fun d hd hs => hh ⟨d, hd, hs⟩),
      combineCylAxisDefectFamily_eq_off_support _ hsep']
    · rfl
    · intro d' hd' hc
      obtain ⟨d, hd, _, hs⟩ :=
        (auxiliaryLiftFirst_mem_translateDefectFamily P i u h d').mp hd'
      exact hh ⟨d, hd, (read d' d hs).mp hc⟩

/-- Every defect of a translated actual patch corresponds to a unique source defect, with
its full componentwise lift-first mask. -/
theorem auxiliaryLiftFirst_defectFamilyEquiv_of_translatePatch
    {Q : Λ →+ Cube} {ψ : Cube → Bool}
    (hP : P = Q) (hψ : physicalInterfaceCubeTranslate u φ = ψ)
    (F : Finset (CylAxisDefect P i φ)) (G : Finset (CylAxisDefect Q i ψ))
    (hF : CylAxisDefectFamilySeparated F) (hG : CylAxisDefectFamilySeparated G)
    (hnF : ∀ d ∈ F, d.support.Nonempty) (hnG : ∀ d ∈ G, d.support.Nonempty)
    (hends : ∀ d ∈ F, PlaneNoBubble (axisRotatedConfig i d.configuration))
    (hpatch : combineCylAxisDefectFamily Q i ψ G hG =
      physicalInterfaceCubeTranslate u (combineCylAxisDefectFamily P i φ F hF)) :
    ∃ E : ↥F ≃ ↥G, ∀ d : ↥F,
      (E d).val.configuration = physicalInterfaceCubeTranslate u d.val.configuration ∧
      ∀ (σ : Cube → Bool) q,
        orientedFaceShift u q ∈ cylLiftFirstFaces Q i (physicalInterfaceCubeTranslate u σ)
          (E d).val.support ↔ q ∈ cylLiftFirstFaces P i σ d.val.support := by
  subst Q
  subst ψ
  let H := auxiliaryLiftFirst_translateDefectFamily P i u hends
  have valid := auxiliaryLiftFirst_translateDefectFamily_valid P i u hends hnF hF
  have hg : H = G := cylAxisDefectFamily_eq_of_patch_eq H G valid.2 hG
    (fun d hd => (valid.1 d hd).1) hnG
    ((auxiliaryLiftFirst_translateDefectFamily_patch P i u hends hF valid.2).trans hpatch.symm)
  subst G
  let f (d : ↥F) : ↥H :=
    ⟨auxiliaryLiftFirst_cylAxisDefect_translate_of_ends P i u d.val
      (fiberEnds_of_rotatedNoBubble i (hends d.val d.property)),
      (auxiliaryLiftFirst_mem_translateDefectFamily P i u hends _).mpr
        ⟨d.val, d.property, rfl, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro d e he
      apply Subtype.ext
      apply CylAxisDefect.ext_of_configuration_support
      · funext c
        have hc := congrArg (fun j : ↥H => j.val.configuration (c + u)) he
        change d.val.configuration (c + u - u) = e.val.configuration (c + u - u) at hc
        simpa only [add_sub_cancel_right] using hc
      · ext x
        have hs := congrArg (fun j : ↥H =>
          x + QuotientAddGroup.mk (axisPlanePoint i u) ∈ j.val.support) he
        change (x + QuotientAddGroup.mk (axisPlanePoint i u) -
          QuotientAddGroup.mk (axisPlanePoint i u) ∈ d.val.support) =
          (x + QuotientAddGroup.mk (axisPlanePoint i u) -
          QuotientAddGroup.mk (axisPlanePoint i u) ∈ e.val.support) at hs
        exact Iff.of_eq (by simpa only [add_sub_cancel_right] using hs)
    · intro e
      obtain ⟨d, hd, hc, hs⟩ :=
        (auxiliaryLiftFirst_mem_translateDefectFamily P i u hends e.val).mp e.property
      exact ⟨⟨d, hd⟩, Subtype.ext
        (CylAxisDefect.ext_of_configuration_support hc.symm hs.symm)⟩
  refine ⟨Equiv.ofBijective f hf, fun d => ⟨rfl, ?_⟩⟩
  intro σ q
  exact cylLiftFirstFaces_spatialTranslate P i σ u d.val.support q

end Family

/-- An active sorting patch has fiber ends: each fiber uses one defect or the reference. -/
theorem auxiliaryLiftFirst_patch_fiberEnds
    {φ : Cube → Bool} {F : Finset (CylAxisDefect P i φ)}
    (hsep : CylAxisDefectFamilySeparated F)
    (href : HasFiberEnds i φ)
    (hF : ∀ d ∈ F, PlaneNoBubble (axisRotatedConfig i d.configuration)) :
    HasFiberEnds i (combineCylAxisDefectFamily P i φ F hsep) := by
  intro c
  have hp (z : ℤ) : axisPlanePoint i (setCubeCoord c i z) = axisPlanePoint i c := by
    fin_cases i <;> rfl
  by_cases h : ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · obtain ⟨d, hd, hs⟩ := h
    have he : fiber i (combineCylAxisDefectFamily P i φ F hsep) c =
        fiber i d.configuration c := by
      funext z
      exact combineCylAxisDefectFamily_eq_on_support F hsep d hd _ (by rwa [hp])
    rw [he]
    exact fiberEnds_of_rotatedNoBubble i (hF d hd) c
  · have he : fiber i (combineCylAxisDefectFamily P i φ F hsep) c = fiber i φ c := by
      funext z
      apply combineCylAxisDefectFamily_eq_off_support F hsep
      intro d hd hs
      exact h ⟨d, hd, (hp z) ▸ hs⟩
    rw [he]
    exact href c

end
end TiltedIsing.Impl.Interface
