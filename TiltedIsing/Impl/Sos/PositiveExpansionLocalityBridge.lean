-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeEquiv
public import TiltedIsing.Impl.Sos.SosPositiveLocalityEquiv

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- A single-component history has a connected overlap graph (Proposition 3.19 [`prop:sos-positive-expansion`]). -/
theorem sosExpansion_single_connected (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    (historyOverlapGraph X.history).Connected := by
  obtain ⟨d, hd⟩ := X.component.nonempty_supp
  apply ((historyOverlapGraph X.history).connected_iff_exists_forall_reachable).mpr
  refine ⟨d, fun e => SimpleGraph.ConnectedComponent.exact ?_⟩
  exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hd).trans
    ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp
      (X.allDefectsInComponent e)).symm

/-- The physical footprint is the union over all defects when there is one component. -/
theorem sosExpansion_single_footprint (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    sosSingleComponentFootprint X = ⋃ d : HistoryDefect X.history,
      historyAssignedFootprint X.history d := by
  ext q
  simp only [sosSingleComponentFootprint, Interface.historyFootprint, Set.mem_iUnion]
  constructor
  · rintro ⟨d, _, hd⟩; exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩; exact ⟨d, X.allDefectsInComponent d, hd⟩

/-- Quotient footprint membership can be tested on any physical representative. -/
theorem sosExpansion_single_mem (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces φ.1) :
    q ∈ sosSingleComponentFootprint X ↔
      (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)).symm
        ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
          q, hq, rfl⟩ ∈ sosExpansionHistoryFootprint X.history := by
  rw [sosExpansion_single_footprint]
  constructor
  · intro hqX
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hqX
    exact Set.mem_iUnion.mpr ⟨d, _, ⟨q, hd, rfl⟩, rfl⟩
  · intro hqX
    obtain ⟨d, x, ⟨r, hr, hxr⟩, he⟩ := Set.mem_iUnion.mp hqX
    have hx := (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ)).symm.injective he
    have hqr := (congrArg Subtype.val hx).symm.trans hxr
    exact Set.mem_iUnion.mpr ⟨d,
      (sosGrouping_assignedFootprint_mem_of_orbit_eq X.history d q r hqr).mpr hr⟩

/-- The canonical component and the connected-history subtype are equivalent, with no
multiplicity from the component label (Proposition 3.19 [`prop:sos-positive-expansion`]). -/
def sosExpansion_singleEquiv :
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ // (historyOverlapGraph h).Connected} ≃
      SosSingleComponentHistory n Θ₁ Θ₂ φ hφ where
  toFun h := ⟨h.1, (sosGrouping_componentOfConnected h.1 h.2).component, by
    intro d
    apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
    exact SimpleGraph.ConnectedComponent.sound (h.2.preconnected d _)⟩
  invFun X := ⟨X.history, sosExpansion_single_connected X⟩
  left_inv _ := rfl
  right_inv X := sosPositiveLocality_singleComponentHistory_ext_of_history_eq rfl

/-- Compare the actual quotient coefficient with the physical-face coefficient. The physical
pattern is saturated by the inherited periods; this retains exactly the source data. -/
theorem sosExpansionCoefficient_eq_physical (t : ℝ)
    (P : Set (SosExpansionPlaquette φ hφ)) :
    sosExpansionCoefficient t P = sosPositiveLocalCoefficient t φ hφ
      {q | ∃ hq : q ∈ orientedReferenceFaces φ.1,
        (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
          (sosOuterSurfaceReference φ hφ)).symm
          ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
            q, hq, rfl⟩ ∈ P} := by
  let e := sosExpansion_singleEquiv (φ := φ) (hφ := hφ)
  have htest (h : {h : twoStepHistory n Θ₁ Θ₂ φ hφ //
      (historyOverlapGraph h).Connected}) :
      sosExpansionHistoryFootprint h.1 = P ↔
      sosSingleComponentFootprint (e h) = {q | ∃ hq : q ∈ orientedReferenceFaces φ.1,
        (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
          (sosOuterSurfaceReference φ hφ)).symm
          ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
            q, hq, rfl⟩ ∈ P} := by
    constructor
    · intro he
      ext q
      constructor
      · intro hq
        have hqφ := historyFootprint_subset (e h).history (e h).component hq
        exact ⟨hqφ, he ▸ (sosExpansion_single_mem (e h) q hqφ).mp hq⟩
      · rintro ⟨hqφ, hq⟩
        exact (sosExpansion_single_mem (e h) q hqφ).mpr (he ▸ hq)
    · intro he
      ext x
      let f := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)
      obtain ⟨q, hq, hqx⟩ := (f x).2
      have hx : f.symm ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
          q, hq, rfl⟩ = x := by
        apply f.injective
        simpa using (Subtype.ext hqx)
      have hm := sosExpansion_single_mem (e h) q hq
      change (q ∈ sosSingleComponentFootprint (e h) ↔ f.symm
        ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q, q, hq, rfl⟩ ∈
          sosExpansionHistoryFootprint h.1) at hm
      rw [hx, he] at hm
      refine hm.symm.trans ?_
      constructor
      · rintro ⟨hq', hp⟩
        change f.symm ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
          q, hq', rfl⟩ ∈ P at hp
        rwa [hx] at hp
      · intro hp
        refine ⟨hq, ?_⟩
        change f.symm ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
          q, hq, rfl⟩ ∈ P
        rwa [hx]
  unfold sosExpansionCoefficient sosPositiveLocalCoefficient
  rw [show (∑' h : SosExpansionComponentHistory P,
      ENNReal.ofReal (Real.exp (-t * h.1.excess))) =
    ∑' h : {h : twoStepHistory n Θ₁ Θ₂ φ hφ // (historyOverlapGraph h).Connected},
      if sosExpansionHistoryFootprint h.1 = P then
        ENNReal.ofReal (Real.exp (-t * h.1.excess)) else 0 from ?_]
  · rw [← e.tsum_eq]
    apply tsum_congr
    intro h
    by_cases hh : sosExpansionHistoryFootprint h.1 = P
    · rw [if_pos hh, if_pos ((htest h).mp hh)]
      rfl
    · rw [if_neg hh, if_neg (fun he => hh ((htest h).mpr he))]
  · let f : {h : {h : twoStepHistory n Θ₁ Θ₂ φ hφ //
          (historyOverlapGraph h).Connected} // sosExpansionHistoryFootprint h.1 = P} ≃
        SosExpansionComponentHistory P :=
      { toFun := fun h => ⟨h.1.1, h.1.2, h.2⟩
        invFun := fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← f.tsum_eq]
    exact tsum_subtype
      {h : {h : twoStepHistory n Θ₁ Θ₂ φ hφ // (historyOverlapGraph h).Connected} |
        sosExpansionHistoryFootprint h.1 = P}
      (fun h => ENNReal.ofReal (Real.exp (-t * h.1.excess)))

end
end TiltedIsing.Impl.Sos
end
