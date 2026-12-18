-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstIncidence
public import TiltedIsing.Impl.Interface.FirstFiberArrowBudget

/-! # The one-step arrow budget for lift-first footprints

The proof keeps the actual transverse direction and its lifted wall levels
(the proof of Lemma 2.15 [`lem:quotient-one-step`]; the proof of Proposition 3.23 [`prop:interface-first-fiber`], as revised ).
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- A reference face whose lifted endpoint is at most one star step from a support
square is selected by the collar of that square's component. -/
theorem liftFirstComponentFaces_mem_of_near (i : Fin 3) (σ : Cube → Bool)
    (E : Set Square) {a : Square} (ha : a ∈ E)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces σ)
    (hnear : sqStarDist (axisPlanePoint i q.1.1) a ≤ 1 ∨
      sqStarDist (axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2)) a ≤ 1) :
    q ∈ liftFirstComponentFaces i σ E a := by
  have hc : a ∈ liftFirstSupportComponent E a := ⟨ha, .refl⟩
  refine ⟨hq, mem_nbhd2_of_sqStarDist_le hc ?_, mem_nbhd2_of_sqStarDist_le hc ?_⟩
  all_goals
    rcases q with ⟨⟨⟨x, y, z⟩, j⟩, o⟩
    rw [sqStarDist_eq_supDist, max_le_iff]
    simp only [sqStarDist_eq_supDist, max_le_iff] at hnear
    fin_cases i <;> fin_cases j <;>
      simp [axisPlanePoint, TiltedIsing.unitVec, Prod.add_def] at hnear ⊢ <;> omega

/-- The actual oriented face at each affected arrow occurrence belongs to the
saturated lift-first footprint, with its correct wall level even at a loop. -/
theorem quotientArrowFace_mem_liftFirstFaces (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (a : QuotientReferenceArrowOccurrence Q S)
    (ha : a.1 ∈ quotientAffectedEdgeOrbits Q D) :
    quotientArrowFace Q S a ∈ liftFirstFaces 2 (sosSpin S.val) (quotientSupportLift Q D) := by
  obtain ⟨v, hv, hnear⟩ := quotientAffectedEdge_has_nearby_support Q D a.1 ha
  let x := (quotientEdgeLift Q a.1).1
  have he : (QuotientAddGroup.mk x : TransverseQuotientSites Q) = a.1.1 :=
    (quotientEdgeLift_endpoints Q a.1).1
  rw [← he] at hnear
  obtain ⟨y, hy, hd⟩ := quotient_nearby_support_lift Q (D : Set _) x v hv hnear
  refine Set.mem_iUnion₂.mpr ⟨y, hy, liftFirstComponentFaces_mem_of_near 2
    (sosSpin S.val) _ hy _ (quotientArrowFace_mem Q S a) (Or.inl ?_)⟩
  change sqStarDist x y ≤ 1
  exact hd

/-- Any collection charged to a fixed directional reference edge in the
one-step estimate has size at most 18. The charge predicate is the required
neighborhood, whose arrows are included by the previous theorem. -/
theorem cylLiftFirst_compatibleArrowIncidence_le_eighteen (Q : FiniteTransverseQuotient)
    (F A : Finset (Finset (TransverseQuotientSites Q)))
    (hF : QuotientActualSupportsCompatible F) (e : QuotientEdgeOrbit Q)
    (hA : ∀ D ∈ A, D ∈ F ∧ e ∈ quotientAffectedEdgeOrbits Q D) :
    A.card ≤ 18 := by
  apply le_trans _ (quotientCompatibleArrowIncidence_le_eighteen Q F hF e)
  apply Finset.card_le_card
  intro D hD
  exact (mem_quotientCompatibleArrowSupports Q F e D).mpr (hA D hD)

end TiltedIsing.Impl.Interface
