-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.TorusCoefficientContractible
import TiltedIsing.Impl.V2.ContractibleLiftExistence
import TiltedIsing.Impl.RG.BulkFirstStepTranslationCarrier
import TiltedIsing.Impl.Lozenge.GeometryPatternTranslate
import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBoundsSixClass

public section

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open scoped Classical

private theorem planeCoefficient_translation {c : PlanePattern → ℝ}
    (hc : ∀ P Q : PlanePattern, rgPlanarTranslationRelated P.1 Q.1 → c P = c Q)
    (P Q : RGPlanarPattern) (h : rgPlanarTranslationRelated P Q) :
    planeCoefficient c P = planeCoefficient c Q := by
  have he := hmsosRgPlanarExtendable_iff_of_translationRelated h
  unfold planeCoefficient
  by_cases hQ : HmsosRgPlanarExtendable Q
  · rw [dite_eq_left (he.mpr hQ), dite_eq_left hQ]
    exact hc _ _ h
  · rw [dite_eq_right (mt he.mp hQ), dite_eq_right hQ]

private theorem planeCoefficient_nonneg {c : PlanePattern → ℝ}
    (hc : ∀ P, 0 ≤ c P) (P : RGPlanarPattern) : 0 ≤ planeCoefficient c P := by
  unfold planeCoefficient
  split_ifs
  · exact hc _
  · exact le_rfl

private theorem torusCoefficient_nonneg (c : GasCoeff) (T : RGTorusShape)
    (P : RGTorusPattern T) : 0 ≤ torusCoefficient c T P := by
  unfold torusCoefficient
  split_ifs
  · exact planeCoefficient_nonneg c.2.1 _
  · exact le_rfl

private theorem coefficientCompletion_pos (c : GasCoeff) (T : RGTorusShape)
    (M : Finset (RGTorusEdgeOrbit T)) : 0 < rgTorusPatternCompletion (torusCoefficient c T) M := by
  unfold rgTorusPatternCompletion
  apply Finset.sum_pos'
  · exact fun C _ ↦ Finset.prod_nonneg fun P _ ↦ torusCoefficient_nonneg c T P
  · exact ⟨∅, by simp [IsAllowedRGFamily], by simp⟩

private theorem exists_projection_of_contractible {T : RGTorusShape} (P : RGTorusPattern T)
    (hP : IsContractible T P) :
    ∃ Q, torusFirstStepPlanarPatternProjection T Q = some P := by
  obtain ⟨e, he⟩ := P.2.1
  have hv : e.1.1 ∈ rgTorusPatternSupport P :=
    Finset.mem_biUnion.mpr ⟨e, he, by simp [rgTorusEdgeOrbitSupport]⟩
  obtain ⟨v, hv'⟩ := quotientHex_surjective _ e.1.1
  obtain ⟨Q, hQ, _⟩ := rgTorusPattern_exists_planarLift_at_of_contractible P hP _ hv v hv'
  exact ⟨Q, hQ⟩

private theorem projection_size {T : RGTorusShape} {P : RGTorusPattern T} {Q : RGPlanarPattern}
    (hQ : torusFirstStepPlanarPatternProjection T Q = some P) :
    rgTorusPatternSize P = rgPlanarPatternSize Q := by
  obtain ⟨hi, rfl⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T Q P).mp hQ
  exact torusFirstStep_projectPlanarPattern_size T Q hi

private theorem projection_edges {T : RGTorusShape} {P : RGTorusPattern T} {Q : RGPlanarPattern}
    (hQ : torusFirstStepPlanarPatternProjection T Q = some P) :
    ∀ e, e ∈ P.1 ↔ ∃ f ∈ Q.1.1, e = rgPlanarEdgeOrbit T f := by
  obtain ⟨hi, rfl⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T Q P).mp hQ
  intro e
  rw [torusFirstStep_projectPlanarPattern_edges T Q hi, Finset.mem_image]
  simp only [rgPlanarPatternEdges, Set.Finite.mem_toFinset]
  exact exists_congr fun f ↦ and_congr_right fun _ ↦ eq_comm

private theorem torusCoefficient_translation (c : GasCoeff) (T : RGTorusShape)
    (P P' : RGTorusPattern T) (h : rgTorusTranslationRelated T P P') :
    torusCoefficient c T P = torusCoefficient c T P' := by
  obtain ⟨d, hP'⟩ := h
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective d
  let L := rgPeriodLattice T.basis
  let τ := rgTranslateTorusVertex L (QuotientAddGroup.mk t)
  let shift (e : RGTorusEdgeOrbit T) : RGTorusEdgeOrbit T :=
    (⟨τ e.1.1, e.1.2⟩, e.2)
  change P'.1 = P.1.image shift at hP'
  have hinj : Function.Injective τ := by
    intro u v h
    refine Prod.ext (add_right_cancel (congrArg Prod.fst h)) ?_
    have hs := congrArg (fun v : QuotientHexVertex L ↦ v.2) h
    exact hs
  have hwhite (e : RGTorusEdgeOrbit T) :
      rgTorusEdgeWhiteEndpoint (shift e) = τ (rgTorusEdgeWhiteEndpoint e) := by
    obtain ⟨v, hv⟩ := quotientHex_surjective L e.1.1
    change quotientNeighbor L (τ e.1.1) e.2 = τ (quotientNeighbor L e.1.1 e.2)
    dsimp only [τ]
    rw [← hv, ← hmsosRgSixClass_quotientHex_translate, quotientNeighbor_mk, quotientNeighbor_mk,
      lozengeNeighbor_translateHex, hmsosRgSixClass_quotientHex_translate]
  have hsupport (v : QuotientHexVertex L) :
      τ v ∈ rgTorusPatternSupport P' ↔ v ∈ rgTorusPatternSupport P := by
    change τ v ∈ rgTorusEdgeFamilySupport P'.1 ↔ v ∈ rgTorusEdgeFamilySupport P.1
    rw [hP']
    simp only [rgTorusEdgeFamilySupport, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
      exact ⟨e, he, by
        simpa only [rgTorusEdgeOrbitSupport, Finset.mem_insert, Finset.mem_singleton,
          show (shift e).1.1 = τ e.1.1 from rfl, hwhite, hinj.eq_iff] using hv⟩
    · rintro ⟨e, he, hv⟩
      exact ⟨shift e, ⟨e, he, rfl⟩, by
        simpa only [rgTorusEdgeOrbitSupport, Finset.mem_insert, Finset.mem_singleton,
          show (shift e).1.1 = τ e.1.1 from rfl, hwhite, hinj.eq_iff] using hv⟩
  let S (A : RGTorusPattern T) := {v | quotientHex L v ∈ rgTorusPatternSupport A}
  have hmem (v : HexVertex) : translateHex t v ∈ S P' ↔ v ∈ S P := by
    change quotientHex L (translateHex t v) ∈ rgTorusPatternSupport P' ↔
      quotientHex L v ∈ rgTorusPatternSupport P
    rw [hmsosRgSixClass_quotientHex_translate]
    exact hsupport _
  let forward : honeycomb.induce (S P) →g honeycomb.induce (S P') :=
    { toFun := fun v ↦ ⟨translateHex t v.1, (hmem _).2 v.2⟩
      map_rel' := fun h ↦ honeycomb_translate_adj t h }
  have hundo (v : HexVertex) : translateHex t (translateHex (-t) v) = v := by
    rcases v with ⟨p, b⟩
    simp [translateHex]
  let backward : honeycomb.induce (S P') →g honeycomb.induce (S P) :=
    { toFun := fun v ↦ ⟨translateHex (-t) v.1, (hmem _).1 (by simpa only [hundo] using v.2)⟩
      map_rel' := fun h ↦ honeycomb_translate_adj (-t) h }
  have hwind : rgTorusPatternNoncontractible P ↔ rgTorusPatternNoncontractible P' := by
    constructor
    · rintro ⟨u, v, hne, he, hr⟩
      refine ⟨forward u, forward v, ?_, ?_, hr.map forward⟩
      · intro huv
        exact hne (Subtype.ext (translateHex_injective t (congrArg Subtype.val huv)))
      · change quotientHex L (translateHex t u.1) = quotientHex L (translateHex t v.1)
        rw [hmsosRgSixClass_quotientHex_translate, hmsosRgSixClass_quotientHex_translate, he]
    · rintro ⟨u, v, hne, he, hr⟩
      refine ⟨backward u, backward v, ?_, ?_, hr.map backward⟩
      · intro huv
        exact hne (Subtype.ext (translateHex_injective (-t) (congrArg Subtype.val huv)))
      · change quotientHex L (translateHex (-t) u.1) = quotientHex L (translateHex (-t) v.1)
        rw [hmsosRgSixClass_quotientHex_translate, hmsosRgSixClass_quotientHex_translate, he]
  by_cases hP : IsContractible T P
  · have hP'' : IsContractible T P' := fun h ↦ hP (hwind.mpr h)
    obtain ⟨Q, hQ⟩ := exists_projection_of_contractible P hP
    obtain ⟨hi, hproj⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T Q P).mp hQ
    let Q' := firstBulkTranslatePattern t Q
    have hs : rgPlanarPatternSupport Q'.1 = translateHex t '' rgPlanarPatternSupport Q.1 := by
      ext v
      change (∃ e ∈ Q'.1.1, e.1 = v ∨ e.2 = v) ↔ _
      rw [firstBulkTranslatePattern_set]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
        rcases hv with hv | hv
        · exact ⟨e.1, ⟨e, he, Or.inl rfl⟩, hv⟩
        · exact ⟨e.2, ⟨e, he, Or.inr rfl⟩, hv⟩
      · rintro ⟨_, ⟨e, he, hx⟩, rfl⟩
        refine ⟨rgTranslatePlanarEdge t e, ⟨e, he, rfl⟩, ?_⟩
        exact hx.imp (congrArg (translateHex t)) (congrArg (translateHex t))
    have hi' : Set.InjOn (quotientHex L) (rgPlanarPatternSupportFinset Q' : Set HexVertex) := by
      rw [rgPlanarPatternSupportFinset_coe, hs]
      rw [rgPlanarPatternSupportFinset_coe] at hi
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      rw [hmsosRgSixClass_quotientHex_translate, hmsosRgSixClass_quotientHex_translate] at huv
      exact congrArg (translateHex t) (hi hu hv (hinj huv))
    have hQ' : torusFirstStepPlanarPatternProjection T Q' = some P' := by
      apply (torusFirstStepPlanarPatternProjection_eq_some_iff T Q' P').mpr
      refine ⟨hi', Subtype.ext ?_⟩
      rw [torusFirstStep_projectPlanarPattern_edges, hP', ← hproj,
        torusFirstStep_projectPlanarPattern_edges]
      change (hmsosRgPlanarEdges (firstBulkTranslatePattern t Q)).image (rgPlanarEdgeOrbit T) =
        ((hmsosRgPlanarEdges Q).image (rgPlanarEdgeOrbit T)).image shift
      rw [firstBulkTranslatePattern_edges, Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro e he
      have hb := Q.blackFirst e (Q.2.1.mem_toFinset.mp he)
      have hb' : (rgTranslatePlanarEdge t e).1.2 = true := hb
      simp only [Function.comp_apply, rgPlanarEdgeOrbit, hb, hb', ite_true]
      apply Prod.ext
      · exact Subtype.ext (hmsosRgSixClass_quotientHex_translate t e.1)
      · have hgrid : gridTriangleTranslate 1 t = translateHex t := by
          funext x
          rcases x with ⟨⟨a, b⟩, i⟩
          change ((a + 1 * t.1, b + 1 * t.2), i) = ((a + t.1, b + t.2), i)
          simp
        simpa only [rgTranslatePlanarEdge, hgrid] using
          edgeOrientation_gridTriangleTranslate 1 t e.1 e.2
    rw [torusCoefficient_eq_of_contractible c hP hQ, torusCoefficient_eq_of_contractible c hP'' hQ']
    exact planeCoefficient_translation c.2.2 _ _ ⟨t, firstBulkTranslatePattern_set t Q⟩
  · have hP' : ¬ IsContractible T P' := fun h ↦ hP (fun hw ↦ h (hwind.mp hw))
    rw [torusCoefficient, torusCoefficient, dite_eq_right (fun h ↦ hP h.1),
      dite_eq_right (fun h ↦ hP' h.1)]

end TiltedIsing.V2
