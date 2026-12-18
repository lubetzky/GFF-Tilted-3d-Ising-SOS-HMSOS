-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberArrowFootprint

/-! # The quotient arrow estimate on the physical first-fiber patch

See the proof of Proposition 3.23 [`prop:interface-first-fiber`]. The radius-two physical footprint contains both
endpoints of every required edge, so its complete walls contain all
required reference arrows.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- A quotient star-neighbor has a nearby lift at every chosen basepoint. -/
theorem quotient_nearby_support_lift (Q : FiniteTransverseQuotient)
    (D : Set (TransverseQuotientSites Q)) (x : Square)
    (v : TransverseQuotientSites Q) (hv : v ∈ D)
    (h : quotientSqStarAdj Q v (QuotientAddGroup.mk x)) :
    ∃ y ∈ quotientSupportLift Q D, sqStarDist x y ≤ 1 := by
  rcases h with he | ⟨a,b,ha,hb,hab⟩
  · refine ⟨x, ?_, ?_⟩
    · change QuotientAddGroup.mk x ∈ D
      simpa [← he] using hv
    · simp [sqStarDist_eq_supDist]
  · refine ⟨a + x - b, ?_, ?_⟩
    · change QuotientAddGroup.mk (a + x - b) ∈ D
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, ha, hb]
      simpa using hv
    · rw [sqStarDist_eq_supDist]
      have hd := hab.2
      dsimp only [Prod.add_def, Prod.sub_def]
      have h₁ : x.1 - (a.1 + x.1 - b.1) = -(a.1-b.1) := by omega
      have h₂ : x.2 - (a.2 + x.2 - b.2) = -(a.2-b.2) := by omega
      rw [h₁,h₂,Int.natAbs_neg,Int.natAbs_neg,hd]

/-- Both endpoints of every affected quotient edge are in the two-square
covering neighborhood used by the complete physical wall footprint. -/
theorem quotientAffectedEdge_endpoints_in_nbhd2 (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) (e : QuotientEdgeOrbit Q)
    (he : e ∈ quotientAffectedEdgeOrbits Q D) :
    (quotientEdgeLift Q e).1 ∈ nbhd2 (quotientSupportLift Q (D : Set _)) ∧
    (quotientEdgeLift Q e).2 ∈ nbhd2 (quotientSupportLift Q (D : Set _)) := by
  obtain ⟨v,hv,hnear⟩ := quotientAffectedEdge_has_nearby_support Q D e he
  have hclass : (QuotientAddGroup.mk (quotientEdgeLift Q e).1 :
      TransverseQuotientSites Q) = e.1 := (quotientEdgeLift_endpoints Q e).1
  rw [← hclass] at hnear
  obtain ⟨y,hy,hd⟩ := quotient_nearby_support_lift Q (D : Set _)
    (quotientEdgeLift Q e).1 v hv hnear
  refine ⟨mem_nbhd2_of_sqStarDist_le hy (hd.trans (by norm_num)),
    mem_nbhd2_of_sqStarDist_le hy ?_⟩
  rw [sqStarDist_eq_supDist] at hd ⊢
  have h₁ := (le_max_left _ _).trans hd
  have h₂ := (le_max_right _ _).trans hd
  rcases e with ⟨v,j⟩
  fin_cases j <;>
    simp only [quotientEdgeLift, quotientDirectionVector, Fin.val_zero,
      Fin.val_one, ite_true, one_ne_zero, ite_false, Prod.add_def] at * <;>
    omega

/-- Every required reference arrow is an actual oriented face in the full
physical footprint. -/
theorem quotientArrowFace_mem_footprint (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (a : QuotientReferenceArrowOccurrence Q S)
    (ha : a.1 ∈ quotientAffectedEdgeOrbits Q D) :
    quotientArrowFace Q S a ∈ thirdStageFootprint Q (sosSpin S.val) (D : Set _) := by
  refine ⟨quotientArrowFace_mem Q S a, ?_⟩
  have h := quotientAffectedEdge_endpoints_in_nbhd2 Q D a.1 ha
  rcases a with ⟨⟨v,j⟩,k⟩
  fin_cases j <;>
    simpa [physicalColumnFootprintMask, quotientArrowFace, squareOfCube,
      quotientEdgeLift, quotientDirectionVector, Prod.add_def] using h

/-- The source arrow count is bounded by the complete physical footprint
count in every allowed first-fiber support. No activity premise is used. -/
theorem quotientReferenceArrowCount_le_physicalFootprint
    (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferenceFace Q S))
    (D : Finset (TransverseQuotientSites Q))
    (hD : D ∈ interfaceFirstBudgetSupports Q S W) :
    quotientReferenceArrowCount Q S D ≤ interfaceFirstBudgetFootprintCount Q S W D := by
  let A := quotientAffectedEdgeOrbits Q D
  let T : Finset (QuotientReferenceArrowOccurrence Q S) := A.sigma (fun _ => Finset.univ)
  let f : QuotientReferenceArrowOccurrence Q S → QuotientReferenceFace Q S := fun a =>
    ⟨quotientOrientedFace Q (quotientArrowFace Q S a),
      ⟨quotientArrowFace Q S a,quotientArrowFace_mem Q S a,rfl⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact quotientArrowFace_orbit_injective Q S (congrArg Subtype.val hab)
  have hsub : T.image f ⊆ W.filter (fun q =>
      q.val ∈ thirdStageQuotientFootprint Q S (D : Set _)) := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    have ha' : a.1 ∈ quotientAffectedEdgeOrbits Q D := (Finset.mem_sigma.mp ha).1
    have hfoot : (f a).val ∈ thirdStageQuotientFootprint Q S (D : Set _) :=
      ⟨quotientArrowFace Q S a,quotientArrowFace_mem_footprint Q S D a ha',rfl⟩
    have hW := (Finset.mem_filter.mp hD).2 hfoot
    obtain ⟨r,hr,he⟩ := hW
    have he' : r = f a := Subtype.ext he
    exact Finset.mem_filter.mpr ⟨he' ▸ hr,hfoot⟩
  have hcard : T.card = quotientReferenceArrowCount Q S D := by
    simp [T,A,Finset.card_sigma,quotientReferenceArrowCount]
  rw [← hcard]
  exact (Finset.card_image_of_injective T hf).symm.le.trans (Finset.card_le_card hsub)

end
end TiltedIsing.Impl.Interface
