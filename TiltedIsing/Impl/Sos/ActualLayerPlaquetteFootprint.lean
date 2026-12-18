-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ActualLayerPlaquetteCarrier
public import TiltedIsing.Impl.Interface.FirstFiberArrowBudget

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical

private theorem quotientAffectedVertex_nearSupport (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) (v : TransverseQuotientSites Q)
    (hv : v ∈ quotientAffectedVertices Q D) :
    ∃ u ∈ (D : Set (TransverseQuotientSites Q)), quotientSqStarAdj Q u v := by
  classical
  rcases (by simpa [quotientAffectedVertices] using hv) with
    ⟨u, hu, j, hvj⟩
  refine ⟨u, hu, ?_⟩
  let x := quotientSiteRepresentative Q u
  have hrep := quotientSiteRepresentative_spec Q u
  have hvj' : (QuotientAddGroup.mk (squareCornerVertex x j) :
      TransverseQuotientSites Q) = v := by
    simpa [x] using hvj
  rw [← hvj']
  fin_cases j
  · left
    simpa [squareCornerVertex, x] using hrep.symm
  · right
    refine ⟨x, squareCornerVertex x 1, hrep, rfl, ?_⟩
    norm_num [SqStarAdj, squareCornerVertex, x, Prod.add_def]
    intro heq
    have he := congrArg Prod.fst heq
    omega
  · right
    refine ⟨x, squareCornerVertex x 2, hrep, rfl, ?_⟩
    norm_num [SqStarAdj, squareCornerVertex, x, Prod.add_def]
    intro heq
    have he := congrArg Prod.snd heq
    omega
  · right
    refine ⟨x, squareCornerVertex x 3, hrep, rfl, ?_⟩
    norm_num [SqStarAdj, squareCornerVertex, x, Prod.add_def]
    intro heq
    have he := congrArg Prod.fst heq
    omega

private theorem quotientAffectedVertex_representative_mem_nbhd2
    (Q : FiniteTransverseQuotient) (D : Finset (TransverseQuotientSites Q))
    (v : TransverseQuotientSites Q) (hv : v ∈ quotientAffectedVertices Q D) :
    quotientSiteRepresentative Q v ∈
      nbhd2 (quotientSupportLift Q (D : Set (TransverseQuotientSites Q))) := by
  obtain ⟨u, hu, hadj⟩ := quotientAffectedVertex_nearSupport Q D v hv
  have hclass : QuotientAddGroup.mk (quotientSiteRepresentative Q v) = v :=
    quotientSiteRepresentative_spec Q v
  obtain ⟨y, hy, hdist⟩ := Interface.quotient_nearby_support_lift Q
    (D : Set (TransverseQuotientSites Q)) (quotientSiteRepresentative Q v) u hu
      (by rw [hclass]; exact hadj)
  exact Interface.mem_nbhd2_of_sqStarDist_le hy
    (hdist.trans (by norm_num : (1 : ℕ) ≤ 2))

/-- Every quotient reference dot or arrow incident to a support is one of the oriented faces in
the physical radius-two footprint of that support (the proof of Lemma 2.15 [`lem:quotient-one-step`]; Definition 3.14 [`def:history-footprint`]). -/
theorem sosAxisReferencePlaquetteFace_mem_thirdStageFootprint
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Finset (TransverseQuotientSites Q)) (q : QuotientReferencePlaquette Q h)
    (hq : quotientReferenceIncident Q h D q) :
    sosAxisReferencePlaquetteFace Q h q ∈
      thirdStageFootprint Q (sosSpin h.1) (D : Set (TransverseQuotientSites Q)) := by
  classical
  cases q with
  | dot v =>
    have hv : v ∈ quotientAffectedVertices Q D := by
      simpa [quotientReferenceIncident] using hq
    have hv' : quotientSiteRepresentative Q v ∈
        nbhd2 (quotientSupportLift Q (D : Set (TransverseQuotientSites Q))) :=
      quotientAffectedVertex_representative_mem_nbhd2 Q D v hv
    refine ⟨sosAxisReferencePlaquetteFace_mem Q h (.dot v), ?_⟩
    simpa [physicalColumnFootprintMask, sosAxisReferencePlaquetteFace,
      squareOfCube] using hv'
  | arrow a =>
    have ha : a.1 ∈ quotientAffectedEdgeOrbits Q D := by
      simpa [quotientReferenceIncident] using hq
    have hface := Interface.quotientArrowFace_mem_footprint Q h D a ha
    simpa [sosAxisReferencePlaquetteFace, thirdStageFootprint,
      thirdStageQuotientFootprint] using hface

end TiltedIsing.Impl.Sos

end
