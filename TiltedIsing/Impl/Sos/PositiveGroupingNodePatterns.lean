-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodePeriodic
public import TiltedIsing.Impl.Sos.PositiveExpansionAssembly

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Passing from the physical face quotient to reference dots and arrows preserves connected
footprints, including quotient paths with prescribed monodromy. -/
theorem sosGrouping_referencePattern_connected
    (A : Set OrientedReferenceFace) (hA : A ⊆ orientedReferenceFaces φ.1)
    (hconn : ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' A)).Connected) :
    ((sosExpansionPlaquetteGraph φ hφ).induce
      ((sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)).symm '' sosOuterPhysicalFootprintOrbits A hA)).Connected := by
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  let U := quotientOrientedFace Q '' A
  let P := e.symm '' sosOuterPhysicalFootprintOrbits A hA
  have hsub : U ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := Set.image_mono hA
  let lift : U → SosStackCoverTile n Θ₁ Θ₂ φ := fun a => ⟨a.1, hsub a.2⟩
  let f : U → P := fun a => ⟨e.symm (lift a), lift a, by
    obtain ⟨r, hr, har⟩ := a.2
    exact ⟨r, hr, har.symm⟩, rfl⟩
  let F : ((quotientPhysicalFaceGraph Q).induce U) →g
      ((sosExpansionPlaquetteGraph φ hφ).induce P) :=
    { toFun := f
      map_rel' := by
        intro a b hab
        obtain ⟨hne, p, q, hpq, hpa, hqb⟩ := hab
        have hp : p ∈ orientedReferenceFaces φ.1 :=
          (mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ (Classical.choose φ.2) φ.1
            (Classical.choose_spec φ.2) p).mp (by
              change quotientOrientedFace Q p ∈ _
              rw [hpa]
              exact hsub a.2)
        have hq : q ∈ orientedReferenceFaces φ.1 :=
          (mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ (Classical.choose φ.2) φ.1
            (Classical.choose_spec φ.2) q).mp (by
              change quotientOrientedFace Q q ∈ _
              rw [hqb]
              exact hsub b.2)
        change (f a).1 ≠ (f b).1 ∧ _
        refine ⟨?_, Or.inl ⟨p, q, hp, hq, ?_, ?_, hpq⟩⟩
        · intro he
          have hx := congrArg (fun x => (e x).1) he
          have ha := congrArg Subtype.val (e.apply_symm_apply (lift a))
          have hb := congrArg Subtype.val (e.apply_symm_apply (lift b))
          exact hne (ha.symm.trans (hx.trans hb))
        · exact (congrArg Subtype.val (e.apply_symm_apply (lift a))).trans hpa.symm
        · exact (congrArg Subtype.val (e.apply_symm_apply (lift b))).trans hqb.symm }
  apply hconn.map F
  rintro ⟨q, x, ⟨r, hr, hxr⟩, hxq⟩
  let a : U := ⟨x.1, r, hr, hxr.symm⟩
  refine ⟨a, Subtype.ext ?_⟩
  change e.symm (lift a) = q
  rw [show lift a = x from Subtype.ext rfl]
  exact hxq

/-- The union over member defects agrees with transporting the whole component footprint. -/
theorem sosGrouping_componentFootprint_eq_physical
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosGrouping_componentFootprint h C =
      (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)).symm ''
          sosOuterPhysicalFootprintOrbits (Interface.historyFootprint h C) (historyFootprint_subset h C) := by
  ext q
  constructor
  · intro hq
    obtain ⟨d, hd, x, ⟨r, hr, hxr⟩, hxq⟩ := Set.mem_iUnion₂.mp hq
    exact ⟨x, ⟨r, Set.mem_iUnion₂.mpr ⟨d, hd, hr⟩, hxr⟩, hxq⟩
  · rintro ⟨x, ⟨r, hr, hxr⟩, hxq⟩
    obtain ⟨d, hd, hr⟩ := Set.mem_iUnion₂.mp hr
    exact Set.mem_iUnion₂.mpr ⟨d, hd, x, ⟨r, hr, hxr⟩, hxq⟩

/-- Canonical components have the source's nonempty connected reference patterns. -/
theorem sosGrouping_componentFootprint_connected
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    ((sosExpansionPlaquetteGraph φ hφ).induce (sosGrouping_componentFootprint h C)).Connected := by
  rw [sosGrouping_componentFootprint_eq_physical]
  exact sosGrouping_referencePattern_connected _ _ ((sosCarriedComponents.{0} h).1.2.2 C).2

/-- The canonical finite collection of source connected component footprints. -/
noncomputable def sosGrouping_footprintCollection
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (W : Set (SosExpansionPlaquette φ hφ))
    (hW : sosRestrictedHistoryAllowed φ hφ W h) : SosExpansionCollection W := by
  let F := Finset.univ.image (sosGrouping_componentFootprint h)
  refine ⟨F, ?_, ?_⟩
  · intro P hP
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hP
    refine ⟨sosGrouping_componentFootprint_connected h C, ?_⟩
    apply Set.Subset.trans (Set.subset_iUnion (sosGrouping_componentFootprint h) C)
    rw [sosGrouping_componentFootprint_union]
    exact (sosExpansionHistoryFootprint_subset_iff h W).mpr hW
  · intro P hP Q hQ hne
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hQ
    exact sosGrouping_componentFootprint_disjoint h C D
      (fun he => hne (congrArg (sosGrouping_componentFootprint h) he))

end TiltedIsing.Impl.Sos

end
