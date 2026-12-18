-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelGraphEmbedding
public import TiltedIsing.Impl.Ising.ContourKernelPeriodicLift
public import TiltedIsing.Impl.Ising.PlanarContourPathBudget
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedGas

import Mathlib.Tactic

/-! # Lifting one confined quotient contour

Under the graph-embedding condition, a zero-extended filling gives the unique planar
contour with the same local boundary. The unit buffer is the support of the source's enlarged
contour neighborhood; it prevents an artificial boundary at the edge of the local section. -/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising.MatchingCylinder

namespace TiltedIsing.Impl.Ising

/-- The cube quotient is injective on the retained finite set whenever its plaquette graph map
is an embedding there. Fixing one orientation reduces cube injectivity to bond injectivity. -/
theorem matchingCylinderCube_inj_of_localGraphEmbedding
    {L : AddSubgroup Cube} (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding L (D : Set Cube)) :
    ∀ x ∈ D, ∀ y ∈ D,
      (QuotientAddGroup.mk x : MatchingCylinder.CubeClass L) = QuotientAddGroup.mk y →
        x = y := by
  intro x hx y hy hxy
  have hbond : MatchingCylinder.project L (x, (0 : Fin 3)) =
      MatchingCylinder.project L (y, (0 : Fin 3)) := by
    change (QuotientAddGroup.mk x, (0 : Fin 3)) =
      (QuotientAddGroup.mk y, (0 : Fin 3))
    exact Prod.ext hxy rfl
  have hxB : (x, (0 : Fin 3)) ∈ contourKernelLocalBonds (D : Set Cube) := by
    simp [contourKernelLocalBonds, hx]
  have hyB : (y, (0 : Fin 3)) ∈ contourKernelLocalBonds (D : Set Cube) := by
    simp [contourKernelLocalBonds, hy]
  have hEq := hGraph.1 hxB hyB hbond
  exact congrArg Prod.fst hEq

/-- Lift a confined quotient contour to its unique planar zero-end contour. The hypothesis
`hGraph` is the actual graph embedding used to preserve the connected boundary. -/
noncomputable def matchingCylinderContour_localPlanarLift
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hbuffer : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧
        x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q) :
    PlanarContour := by
  classical
  letI : DecidableEq (MatchingCylinderPlaquette P) :=
    matchingCylinderPlaquetteDecidableEq P
  let F := matchingCylinderLocalFillingLift P D γ.filling
  have hinj := matchingCylinderCube_inj_of_localGraphEmbedding D hGraph
  have hS : ∀ p, p ∈ γ.boundary_finite.toFinset ↔
      p ∈ matchingCylinderBoundary P γ.filling := by
    intro p
    exact γ.boundary_finite.mem_toFinset
  have hcover := matchingCylinderBoundary_localCover P D γ.filling hbuffer hfillcover
  have hboundary := matchingCylinderLocalFillingLift_boundarySet_eq
    P D γ.filling γ.boundary_finite.toFinset hS hbuffer
  have hcoverFin : ∀ p ∈ γ.boundary_finite.toFinset,
      ∃ b ∈ matchingCylinderLocalBondSet D, matchingCylinderPlaquetteMk P b = p :=
    fun p hp => hcover p ((hS p).1 hp)
  let e := matchingCylinderLocalBoundaryRepresentativeEquiv P D
    γ.boundary_finite.toFinset hinj hcoverFin
  let pToFinset :
      {p : MatchingCylinderPlaquette P // p ∈ matchingCylinderBoundary P γ.filling} ≃
        {p : MatchingCylinderPlaquette P // p ∈ γ.boundary_finite.toFinset} :=
    { toFun := fun p => ⟨p.1, (hS p.1).2 p.2⟩
      invFun := fun p => ⟨p.1, (hS p.1).1 p.2⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  let eSet := pToFinset.trans e.symm
  have hgraphIso :
      (matchingCylinderPlaquetteGraph P).induce
          (matchingCylinderBoundary P γ.filling) ≃g
        planarPlaquetteGraph.induce
          (matchingCylinderLocalBoundaryBondSet P D γ.boundary_finite.toFinset : Set Bond) := by
    refine ⟨eSet, ?_⟩
    intro p q
    simp only [planarPlaquetteGraph, matchingCylinderPlaquetteGraph,
      SimpleGraph.induce_adj, SimpleGraph.fromRel_adj]
    change ((eSet p).1 ≠ (eSet q).1 ∧
        (TiltedIsing.PlaquetteAdj (eSet p).1 (eSet q).1 ∨
          TiltedIsing.PlaquetteAdj (eSet q).1 (eSet p).1)) ↔
      (p.1 ≠ q.1 ∧
        (matchingCylinderPlaquetteAdj P p.1 q.1 ∨
          matchingCylinderPlaquetteAdj P q.1 p.1))
    have hpLocal : (eSet p).1 ∈
        matchingCylinderLocalBoundaryBondSet P D γ.boundary_finite.toFinset :=
      (eSet p).2
    have hqLocal : (eSet q).1 ∈
        matchingCylinderLocalBoundaryBondSet P D γ.boundary_finite.toFinset :=
      (eSet q).2
    have hpD : (eSet p).1.1 ∈ D :=
      ((mem_matchingCylinderLocalBondSet_iff D (eSet p).1).1
        (Finset.mem_filter.mp hpLocal).1).1
    have hqD : (eSet q).1.1 ∈ D :=
      ((mem_matchingCylinderLocalBondSet_iff D (eSet q).1).1
        (Finset.mem_filter.mp hqLocal).1).1
    have hpGraph : (eSet p).1 ∈ contourKernelLocalBonds (D : Set Cube) := hpD
    have hqGraph : (eSet q).1 ∈ contourKernelLocalBonds (D : Set Cube) := hqD
    have hpRep : matchingCylinderPlaquetteMk P (eSet p).1 = p.1 := by
      change matchingCylinderPlaquetteMk P (e.symm (pToFinset p)).1 = p.1
      exact congrArg Subtype.val (e.apply_symm_apply (pToFinset p))
    have hqRep : matchingCylinderPlaquetteMk P (eSet q).1 = q.1 := by
      change matchingCylinderPlaquetteMk P (e.symm (pToFinset q)).1 = q.1
      exact congrArg Subtype.val (e.apply_symm_apply (pToFinset q))
    have hneEquiv : (eSet p).1 ≠ (eSet q).1 ↔ p.1 ≠ q.1 := by
      constructor
      · intro hneq hpq
        exact hneq (congrArg (fun z => (eSet z).1) (Subtype.ext hpq))
      · intro hneq hbq
        have hsub : eSet p = eSet q := by
          apply Subtype.ext
          exact hbq
        exact hneq (congrArg Subtype.val (eSet.injective hsub))
    have hadj := hGraph.2 (eSet p).1 (eSet q).1 hpGraph hqGraph
    have hadjRev := hGraph.2 (eSet q).1 (eSet p).1 hqGraph hpGraph
    have hquot : MatchingCylinder.Adjacent (matchingPeriodLattice P)
        (MatchingCylinder.project (matchingPeriodLattice P) (eSet p).1)
        (MatchingCylinder.project (matchingPeriodLattice P) (eSet q).1) ↔
        matchingCylinderPlaquetteAdj P p.1 q.1 := by
      change MatchingCylinder.Adjacent (matchingPeriodLattice P)
          (matchingCylinderPlaquetteMk P (eSet p).1)
          (matchingCylinderPlaquetteMk P (eSet q).1) ↔ _
      rw [hpRep, hqRep]
      rfl
    have hquotRev : MatchingCylinder.Adjacent (matchingPeriodLattice P)
        (MatchingCylinder.project (matchingPeriodLattice P) (eSet q).1)
        (MatchingCylinder.project (matchingPeriodLattice P) (eSet p).1) ↔
        matchingCylinderPlaquetteAdj P q.1 p.1 := by
      change MatchingCylinder.Adjacent (matchingPeriodLattice P)
          (matchingCylinderPlaquetteMk P (eSet q).1)
          (matchingCylinderPlaquetteMk P (eSet p).1) ↔ _
      rw [hqRep, hpRep]
      rfl
    constructor
    · rintro ⟨hneq, hadj' | hadj'⟩
      · exact ⟨hneEquiv.mp hneq, Or.inl (hquot.mp (hadj.mpr hadj'))⟩
      · exact ⟨hneEquiv.mp hneq, Or.inr (hquotRev.mp (hadjRev.mpr hadj'))⟩
    · rintro ⟨hne', hquot' | hquot'⟩
      · exact ⟨hneEquiv.mpr hne', Or.inl (hadj.mp (hquot.mpr hquot'))⟩
      · exact ⟨hneEquiv.mpr hne', Or.inr (hadjRev.mp (hquotRev.mpr hquot'))⟩
  have hconnQ :
      ((matchingCylinderPlaquetteGraph P).induce
        (matchingCylinderBoundary P γ.filling)).Connected := by
    exact γ.boundary_connected
  have hconnPlanar :
      (planarPlaquetteGraph.induce
        (planarFillingBoundary F)).Connected := by
    rw [hboundary]
    exact hgraphIso.connected_iff.mp hconnQ
  have hnonempty : (planarFillingBoundary F).Nonempty := by
    obtain ⟨p, hp⟩ := γ.boundary_nonempty
    let b := eSet ⟨p, hp⟩
    refine ⟨b.1, ?_⟩
    rw [hboundary]
    exact b.2
  refine ⟨F, matchingCylinderLocalFillingLift_finite P D γ.filling,
    hnonempty, ?_, hconnPlanar⟩
  rw [hboundary]
  exact (matchingCylinderLocalBoundaryBondSet P D γ.boundary_finite.toFinset).finite_toSet

/-- The zero-end filling is the one transported by the lift. -/
theorem matchingCylinderContour_localPlanarLift_filling
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hbuffer : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧
        x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q) :
    (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover).filling =
      matchingCylinderLocalFillingLift P D γ.filling := by
  simp [matchingCylinderContour_localPlanarLift]

/-- The lifted contour has the same mass as the quotient contour. -/
theorem matchingCylinderContour_localPlanarLift_size
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hbuffer : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧
        x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q) :
    planarContourSize
      (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover) =
        matchingCylinderContourSize γ := by
  let S := γ.boundary_finite.toFinset
  have hS : ∀ p, p ∈ S ↔ p ∈ matchingCylinderBoundary P γ.filling := by
    intro p
    simpa [S] using γ.boundary_finite.mem_toFinset
  have hinj := matchingCylinderCube_inj_of_localGraphEmbedding D hGraph
  have hmass := matchingCylinderLocalFillingLift_mass_eq
    P D γ.filling S (fun p => hS p) hinj hbuffer hfillcover
  rw [planarContourSize, matchingCylinderContour_localPlanarLift_filling,
    matchingCylinderContourSize]
  rw [hmass]
  exact (Set.ncard_eq_toFinset_card _ γ.boundary_finite).symm

/-- A planar contour with its filling and one-cell buffer retained in `D` has no boundary
bonds outside the local bond carrier. -/
theorem planarFillingBoundary_subset_localBondSet_of_buffer
    (D : Finset Cube) (F : PlanarContour)
    (hbuffer : ∀ x, F.filling x = true →
      x ∈ D ∧ ∀ i : Fin 3,
        x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D) :
    planarFillingBoundary F.filling ⊆
      (matchingCylinderLocalBondSet D : Set Bond) := by
  intro b hb
  change F.filling b.1 ≠ F.filling (b.1 + TiltedIsing.unitVec b.2) at hb
  by_cases hbase : F.filling b.1 = true
  · obtain ⟨hbaseD, hnear⟩ := hbuffer b.1 hbase
    exact (mem_matchingCylinderLocalBondSet_iff D b).2
      ⟨hbaseD, (hnear b.2).1⟩
  · have hbaseFalse : F.filling b.1 = false := by
      cases h : F.filling b.1 <;> simp_all
    have hhead : F.filling (b.1 + TiltedIsing.unitVec b.2) = true := by
      cases hh : F.filling (b.1 + TiltedIsing.unitVec b.2) with
      | true => rfl
      | false => exact False.elim (hb (by rw [hbaseFalse, hh]))
    obtain ⟨hheadD, hnear⟩ :=
      hbuffer (b.1 + TiltedIsing.unitVec b.2) hhead
    have hbaseD : b.1 ∈ D := by
      have hback := (hnear b.2).2
      have hcancel : b.1 + TiltedIsing.unitVec b.2 -
          TiltedIsing.unitVec b.2 = b.1 := by simp
      rw [← hcancel]
      exact hback
    exact (mem_matchingCylinderLocalBondSet_iff D b).2 ⟨hbaseD, hheadD⟩

/-- The planar local carrier condition: every filled cube and its six unit neighbors are in the
retained set. This is the filling form of the source enlarged-contour condition. -/
def planarContour_localBuffer (D : Finset Cube) (γ : PlanarContour) : Prop :=
  ∀ x, γ.filling x = true →
    x ∈ D ∧ ∀ i : Fin 3,
      x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D

/-- The periodic local carrier condition: every filled quotient cube has a retained planar
representative whose unit neighborhood is retained. -/
def matchingCylinderContour_localBuffer
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (γ : MatchingCylinderContour P) : Prop :=
  ∀ q, γ.filling q = true →
    ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q ∧
      ∀ i : Fin 3,
        x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D

/-- Reconstruct the confined quotient contour from its planar zero-end filling. The boundary
is the image of the planar boundary under the quotient, and transports its connectedness.
This is the inverse half of the one-contour carrier correspondence. -/
noncomputable def matchingCylinderContour_localPlanarInverse
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (γ : PlanarContour)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hlocal : planarContour_localBuffer D γ) :
    {δ : MatchingCylinderContour P // matchingCylinderContour_localBuffer P D δ} := by
  classical
  letI : DecidableEq (MatchingCylinderPlaquette P) :=
    matchingCylinderPlaquetteDecidableEq P
  let hinj := matchingCylinderCube_inj_of_localGraphEmbedding D hGraph
  let E := matchingCylinderLocalFillingLiftEquiv P D hinj
  let τsub := E.symm ⟨γ.filling, by
    intro x hx
    exact (hlocal x hx).1⟩
  let τ := τsub.1
  have hfillEq : matchingCylinderLocalFillingLift P D τ = γ.filling := by
    exact congrArg Subtype.val (E.apply_symm_apply ⟨γ.filling, by
      intro x hx
      exact (hlocal x hx).1⟩)
  have hbuffer : ∀ x ∈ D, τ (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧
        x - TiltedIsing.unitVec i ∈ D := by
    intro x hx hq i
    have hfx : γ.filling x = true := by
      have h := congrFun hfillEq x
      rw [matchingCylinderLocalFillingLift, if_pos hx, hq] at h
      exact h.symm
    exact (hlocal x hfx).2 i
  have hfillcover : ∀ q, τ q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q := by
    intro q hq
    have hqmem : q ∈ {q | τsub.1 q = true} := by simpa [τ] using hq
    obtain ⟨x, hx, hqeq⟩ := τsub.property hqmem
    exact ⟨x, hx, hqeq⟩
  let S := γ.boundary_finite.toFinset.image (matchingCylinderPlaquetteMk P)
  have hS : ∀ p, p ∈ S ↔ p ∈ matchingCylinderBoundary P τ := by
    intro p
    constructor
    · intro hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      have hbPlanar : b ∈ planarFillingBoundary γ.filling :=
        γ.boundary_finite.mem_toFinset.mp hb
      have hbLocal := planarFillingBoundary_subset_localBondSet_of_buffer D γ hlocal hbPlanar
      have hbLift : b ∈ planarFillingBoundary
          (matchingCylinderLocalFillingLift P D τ) := by
        rw [hfillEq]
        exact hbPlanar
      exact ((matchingCylinderLocalFillingLift_boundary_exact
        P D τ hbuffer b).mp hbLift).2
    · intro hp
      obtain ⟨b, hbLocal, hbp⟩ :=
        matchingCylinderBoundary_localCover P D τ hbuffer hfillcover p hp
      have hp' : matchingCylinderPlaquetteMk P b ∈ matchingCylinderBoundary P τ := by
        rw [hbp]
        exact hp
      have hbLift := (matchingCylinderLocalFillingLift_boundary_exact
        P D τ hbuffer b).mpr ⟨hbLocal, hp'⟩
      have hbPlanar : b ∈ planarFillingBoundary γ.filling := by
        rw [← hfillEq]
        exact hbLift
      exact Finset.mem_image.mpr
        ⟨b, γ.boundary_finite.mem_toFinset.mpr hbPlanar, hbp⟩
  have hcover : ∀ p ∈ S,
      ∃ b ∈ matchingCylinderLocalBondSet D, matchingCylinderPlaquetteMk P b = p := by
    intro p hp
    obtain ⟨b, hb, hbp⟩ := Finset.mem_image.mp hp
    exact ⟨b,
      (planarFillingBoundary_subset_localBondSet_of_buffer D γ hlocal
        (γ.boundary_finite.mem_toFinset.mp hb)), hbp⟩
  have hboundaryLift := matchingCylinderLocalFillingLift_boundarySet_eq
    P D τ S hS hbuffer
  have hboundary : planarFillingBoundary γ.filling =
      (matchingCylinderLocalBoundaryBondSet P D S : Set Bond) := by
    rw [← hfillEq]
    exact hboundaryLift
  let e := matchingCylinderLocalBoundaryRepresentativeEquiv P D S hinj hcover
  let pToFinset :
      {p : MatchingCylinderPlaquette P // p ∈ matchingCylinderBoundary P τ} ≃
        {p : MatchingCylinderPlaquette P // p ∈ S} :=
    { toFun := fun p => ⟨p.1, (hS p.1).2 p.2⟩
      invFun := fun p => ⟨p.1, (hS p.1).1 p.2⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  let eSet := pToFinset.trans e.symm
  have hgraphIso :
      (matchingCylinderPlaquetteGraph P).induce
          (matchingCylinderBoundary P τ) ≃g
        planarPlaquetteGraph.induce
          (matchingCylinderLocalBoundaryBondSet P D S : Set Bond) := by
    refine ⟨eSet, ?_⟩
    intro p q
    simp only [planarPlaquetteGraph, matchingCylinderPlaquetteGraph,
      SimpleGraph.induce_adj, SimpleGraph.fromRel_adj]
    change ((eSet p).1 ≠ (eSet q).1 ∧
        (TiltedIsing.PlaquetteAdj (eSet p).1 (eSet q).1 ∨
          TiltedIsing.PlaquetteAdj (eSet q).1 (eSet p).1)) ↔
      (p.1 ≠ q.1 ∧
        (matchingCylinderPlaquetteAdj P p.1 q.1 ∨
          matchingCylinderPlaquetteAdj P q.1 p.1))
    have hpLocal : (eSet p).1 ∈ matchingCylinderLocalBoundaryBondSet P D S :=
      (eSet p).2
    have hqLocal : (eSet q).1 ∈ matchingCylinderLocalBoundaryBondSet P D S :=
      (eSet q).2
    have hpD : (eSet p).1.1 ∈ D :=
      ((mem_matchingCylinderLocalBondSet_iff D (eSet p).1).1
        (Finset.mem_filter.mp hpLocal).1).1
    have hqD : (eSet q).1.1 ∈ D :=
      ((mem_matchingCylinderLocalBondSet_iff D (eSet q).1).1
        (Finset.mem_filter.mp hqLocal).1).1
    have hpGraph : (eSet p).1 ∈ contourKernelLocalBonds (D : Set Cube) := hpD
    have hqGraph : (eSet q).1 ∈ contourKernelLocalBonds (D : Set Cube) := hqD
    have hpRep : matchingCylinderPlaquetteMk P (eSet p).1 = p.1 := by
      change matchingCylinderPlaquetteMk P (e.symm (pToFinset p)).1 = p.1
      exact congrArg Subtype.val (e.apply_symm_apply (pToFinset p))
    have hqRep : matchingCylinderPlaquetteMk P (eSet q).1 = q.1 := by
      change matchingCylinderPlaquetteMk P (e.symm (pToFinset q)).1 = q.1
      exact congrArg Subtype.val (e.apply_symm_apply (pToFinset q))
    have hneEquiv : (eSet p).1 ≠ (eSet q).1 ↔ p.1 ≠ q.1 := by
      constructor
      · intro hneq hpq
        exact hneq (congrArg (fun z => (eSet z).1) (Subtype.ext hpq))
      · intro hneq hbq
        have hsub : eSet p = eSet q := by
          apply Subtype.ext
          exact hbq
        exact hneq (congrArg Subtype.val (eSet.injective hsub))
    have hadj := hGraph.2 (eSet p).1 (eSet q).1 hpGraph hqGraph
    have hadjRev := hGraph.2 (eSet q).1 (eSet p).1 hqGraph hpGraph
    have hquot : MatchingCylinder.Adjacent (matchingPeriodLattice P)
        (MatchingCylinder.project (matchingPeriodLattice P) (eSet p).1)
        (MatchingCylinder.project (matchingPeriodLattice P) (eSet q).1) ↔
        matchingCylinderPlaquetteAdj P p.1 q.1 := by
      change MatchingCylinder.Adjacent (matchingPeriodLattice P)
          (matchingCylinderPlaquetteMk P (eSet p).1)
          (matchingCylinderPlaquetteMk P (eSet q).1) ↔ _
      rw [hpRep, hqRep]
      rfl
    have hquotRev : MatchingCylinder.Adjacent (matchingPeriodLattice P)
        (MatchingCylinder.project (matchingPeriodLattice P) (eSet q).1)
        (MatchingCylinder.project (matchingPeriodLattice P) (eSet p).1) ↔
        matchingCylinderPlaquetteAdj P q.1 p.1 := by
      change MatchingCylinder.Adjacent (matchingPeriodLattice P)
          (matchingCylinderPlaquetteMk P (eSet q).1)
          (matchingCylinderPlaquetteMk P (eSet p).1) ↔ _
      rw [hqRep, hpRep]
      rfl
    constructor
    · rintro ⟨hneq, hadj' | hadj'⟩
      · exact ⟨hneEquiv.mp hneq, Or.inl (hquot.mp (hadj.mpr hadj'))⟩
      · exact ⟨hneEquiv.mp hneq, Or.inr (hquotRev.mp (hadjRev.mpr hadj'))⟩
    · rintro ⟨hne', hquot' | hquot'⟩
      · exact ⟨hneEquiv.mpr hne', Or.inl (hadj.mp (hquot.mpr hquot'))⟩
      · exact ⟨hneEquiv.mpr hne', Or.inr (hadjRev.mp (hquotRev.mpr hquot'))⟩
  have hnonempty : (matchingCylinderBoundary P τ).Nonempty := by
    obtain ⟨b, hb⟩ := γ.boundary_nonempty
    have hpS : matchingCylinderPlaquetteMk P b ∈ S :=
      Finset.mem_image.mpr ⟨b, γ.boundary_finite.mem_toFinset.mpr hb, rfl⟩
    exact ⟨matchingCylinderPlaquetteMk P b, (hS _).1 hpS⟩
  have hfinite : (matchingCylinderBoundary P τ).Finite := by
    have hset : (S : Set (MatchingCylinderPlaquette P)) =
        matchingCylinderBoundary P τ := by
      ext p
      exact hS p
    rw [← hset]
    exact S.finite_toSet
  have hconnected :
      ((matchingCylinderPlaquetteGraph P).induce
        (matchingCylinderBoundary P τ)).Connected := by
    have hconnPlanar : (planarPlaquetteGraph.induce
        (planarFillingBoundary γ.filling)).Connected := γ.boundary_connected
    rw [hboundary] at hconnPlanar
    exact hgraphIso.connected_iff.mpr hconnPlanar
  let δ : MatchingCylinderContour P :=
    ⟨τ, (D.finite_toSet.image fun x : Cube =>
        (QuotientAddGroup.mk x : MatchingCylinderCube P)).subset τsub.property,
      hnonempty, hfinite, hconnected⟩
  refine ⟨δ, ?_⟩
  intro q hq
  obtain ⟨x, hx, hxq⟩ := hfillcover q hq
  refine ⟨x, hx, hxq, ?_⟩
  rw [← hxq] at hq
  exact hbuffer x hx hq

private theorem planarContour_ext_of_filling_eq {γ δ : PlanarContour}
    (h : γ.filling = δ.filling) : γ = δ := by
  cases γ with
  | mk f hf hn hb hc =>
    cases δ with
    | mk g hg hn' hb' hc' =>
      dsimp at h
      subst g
      rfl

private theorem matchingCylinderContour_ext_of_filling_eq
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    {γ δ : MatchingCylinderContour P} (h : γ.filling = δ.filling) : γ = δ := by
  cases γ with
  | mk f hf hn hb hc =>
    cases δ with
    | mk g hg hn' hb' hc' =>
      dsimp at h
      subst g
      rfl

/-- The confined quotient and planar contour carriers are equivalent under the graph
embedding. The forward map is the unique zero-end lift; the inverse descends the filling and
uses the same local graph to recover boundary connectivity. -/
noncomputable def matchingCylinderLocalContourPlanarEquiv
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube)) :
    {γ : MatchingCylinderContour P // matchingCylinderContour_localBuffer P D γ} ≃
      {γ : PlanarContour // planarContour_localBuffer D γ} where
  toFun γ := by
    let hinj := matchingCylinderCube_inj_of_localGraphEmbedding D hGraph
    have hbuffer : ∀ x ∈ D, γ.1.filling (QuotientAddGroup.mk x) = true →
        ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧
          x - TiltedIsing.unitVec i ∈ D := by
      intro x hx hq i
      obtain ⟨y, hy, hyq, hnear⟩ := γ.2 (QuotientAddGroup.mk x) hq
      have hyx : y = x := hinj y hy x hx hyq
      simpa [hyx] using hnear i
    have hfillcover : ∀ q, γ.1.filling q = true →
        ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q := by
      intro q hq
      obtain ⟨x, hx, hxq, _⟩ := γ.2 q hq
      exact ⟨x, hx, hxq⟩
    let δ := matchingCylinderContour_localPlanarLift P D γ.1 hGraph hbuffer hfillcover
    refine ⟨δ, ?_⟩
    intro x hfx
    change matchingCylinderLocalFillingLift P D γ.1.filling x = true at hfx
    by_cases hx : x ∈ D
    · have hq : γ.1.filling (QuotientAddGroup.mk x) = true := by
        simpa [matchingCylinderLocalFillingLift, hx] using hfx
      exact ⟨hx, hbuffer x hx hq⟩
    · simp [matchingCylinderLocalFillingLift, hx] at hfx
  invFun γ := matchingCylinderContour_localPlanarInverse P D γ.1 hGraph γ.2
  left_inv γ := by
    dsimp
    apply Subtype.ext
    apply matchingCylinderContour_ext_of_filling_eq
    classical
    let hinj := matchingCylinderCube_inj_of_localGraphEmbedding D hGraph
    let E := matchingCylinderLocalFillingLiftEquiv P D hinj
    have hsupport : {q | γ.1.filling q = true} ⊆
        (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) '' (D : Set Cube) := by
      intro q hq
      obtain ⟨x, hx, hxq, _⟩ := γ.2 q hq
      exact ⟨x, hx, hxq⟩
    let orig : {τ : MatchingCylinderCube P → Bool //
        {q | τ q = true} ⊆
          (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) '' (D : Set Cube)} :=
      ⟨γ.1.filling, hsupport⟩
    let lifted : {F : Cube → Bool // {x | F x = true} ⊆ (D : Set Cube)} :=
      E orig
    have hinverse : E.symm lifted = orig := by
      simpa [lifted] using E.symm_apply_apply orig
    change (E.symm lifted).1 = γ.1.filling
    exact congrArg Subtype.val hinverse
  right_inv γ := by
    dsimp
    apply Subtype.ext
    apply planarContour_ext_of_filling_eq
    classical
    let hinj := matchingCylinderCube_inj_of_localGraphEmbedding D hGraph
    let E := matchingCylinderLocalFillingLiftEquiv P D hinj
    have hlocalSupport : {x | γ.1.filling x = true} ⊆ (D : Set Cube) := by
      intro x hx
      exact (γ.2 x hx).1
    let planar : {F : Cube → Bool // {x | F x = true} ⊆ (D : Set Cube)} :=
      ⟨γ.1.filling, hlocalSupport⟩
    let descended := E.symm planar
    have hdescended : E descended = planar := E.apply_symm_apply planar
    change matchingCylinderLocalFillingLift P D (descended.1) = γ.1.filling
    exact congrArg Subtype.val hdescended

/-- The local-buffer condition supplies both the one-cell buffer and the support cover needed by
the zero-extension construction. -/
theorem matchingCylinderContour_localBuffer_data
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hlocal : matchingCylinderContour_localBuffer P D γ) :
    (∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧
        x - TiltedIsing.unitVec i ∈ D) ∧
    (∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q) := by
  let hinj := matchingCylinderCube_inj_of_localGraphEmbedding D hGraph
  constructor
  · intro x hx hq i
    obtain ⟨y, hy, hyq, hnear⟩ := hlocal (QuotientAddGroup.mk x) hq
    have hyx : y = x := hinj y hy x hx hyq
    simpa [hyx] using hnear i
  · intro q hq
    obtain ⟨x, hx, hxq, _⟩ := hlocal q hq
    exact ⟨x, hx, hxq⟩

/-- The boundary of the unique planar lift is exactly the set of retained local representatives
of the quotient boundary. -/
theorem matchingCylinderContour_localPlanarLift_boundarySet_eq
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hbuffer : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧
        x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q) :
    planarFillingBoundary
        (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover).filling =
      (matchingCylinderLocalBoundaryBondSet P D γ.boundary_finite.toFinset : Set Bond) := by
  let S := γ.boundary_finite.toFinset
  have hS : ∀ p, p ∈ S ↔ p ∈ matchingCylinderBoundary P γ.filling := by
    intro p
    exact γ.boundary_finite.mem_toFinset
  rw [matchingCylinderContour_localPlanarLift_filling]
  exact matchingCylinderLocalFillingLift_boundarySet_eq P D γ.filling S hS hbuffer

private theorem localLift_plaquetteAdj_symm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem matchingCylinderPlaquetteAdj_symm_localLift
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    {p q : MatchingCylinderPlaquette P}
    (h : matchingCylinderPlaquetteAdj P p q) :
    matchingCylinderPlaquetteAdj P q p := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  exact ⟨b', b, hb', hb, localLift_plaquetteAdj_symm hadj⟩

private theorem matchingCylinderGraphAdj_toAdjacent_localLift
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    {p q : MatchingCylinderPlaquette P}
    (h : (matchingCylinderPlaquetteGraph P).Adj p q) :
    MatchingCylinder.Adjacent (matchingPeriodLattice P) p q := by
  change p ≠ q ∧ (matchingCylinderPlaquetteAdj P p q ∨
    matchingCylinderPlaquetteAdj P q p) at h
  change matchingCylinderPlaquetteAdj P p q
  rcases h.2 with hpq | hqp
  · exact hpq
  · exact matchingCylinderPlaquetteAdj_symm_localLift P hqp

private theorem planarPlaquetteAdj_to_graphAdj_localLift {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : planarPlaquetteGraph.Adj b b' := by
  change b ≠ b' ∧
    (TiltedIsing.PlaquetteAdj b b' ∨ TiltedIsing.PlaquetteAdj b' b)
  exact ⟨h.1, Or.inl h⟩

private theorem planarGraphAdj_to_plaquetteAdj_localLift {b b' : Bond}
    (h : planarPlaquetteGraph.Adj b b') : TiltedIsing.PlaquetteAdj b b' := by
  change b ≠ b' ∧
    (TiltedIsing.PlaquetteAdj b b' ∨ TiltedIsing.PlaquetteAdj b' b) at h
  rcases h.2 with h | h
  · exact h
  · exact localLift_plaquetteAdj_symm h

/-- The graph-embedding condition transports the complete hard-core relation between confined
quotient contours and their planar lifts. -/
theorem matchingCylinderContoursIncompatible_iff_localPlanarLift
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (γ δ : MatchingCylinderContour P)
    (hbufferγ : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧
        x - TiltedIsing.unitVec i ∈ D)
    (hfillcoverγ : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q)
    (hbufferδ : ∀ x ∈ D, δ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧
        x - TiltedIsing.unitVec i ∈ D)
    (hfillcoverδ : ∀ q, δ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q) :
    matchingCylinderContoursIncompatible γ δ ↔
      planarContourIncompatible
        (matchingCylinderContour_localPlanarLift P D γ hGraph hbufferγ hfillcoverγ)
        (matchingCylinderContour_localPlanarLift P D δ hGraph hbufferδ hfillcoverδ) := by
  let γp := matchingCylinderContour_localPlanarLift P D γ hGraph hbufferγ hfillcoverγ
  let δp := matchingCylinderContour_localPlanarLift P D δ hGraph hbufferδ hfillcoverδ
  have hlocalγ : planarContour_localBuffer D γp := by
    intro x hx
    have hext : matchingCylinderLocalFillingLift P D γ.filling x = true := by
      rw [← matchingCylinderContour_localPlanarLift_filling P D γ hGraph
        hbufferγ hfillcoverγ]
      exact hx
    by_cases hxD : x ∈ D
    · have hq : γ.filling (QuotientAddGroup.mk x) = true := by
        simpa [matchingCylinderLocalFillingLift, hxD] using hext
      exact ⟨hxD, hbufferγ x hxD hq⟩
    · simp [matchingCylinderLocalFillingLift, hxD] at hext
  have hlocalδ : planarContour_localBuffer D δp := by
    intro x hx
    have hext : matchingCylinderLocalFillingLift P D δ.filling x = true := by
      rw [← matchingCylinderContour_localPlanarLift_filling P D δ hGraph
        hbufferδ hfillcoverδ]
      exact hx
    by_cases hxD : x ∈ D
    · have hq : δ.filling (QuotientAddGroup.mk x) = true := by
        simpa [matchingCylinderLocalFillingLift, hxD] using hext
      exact ⟨hxD, hbufferδ x hxD hq⟩
    · simp [matchingCylinderLocalFillingLift, hxD] at hext
  have hcoverγ : ∀ p ∈ matchingCylinderBoundary P γ.filling,
      ∃ b ∈ matchingCylinderLocalBondSet D, matchingCylinderPlaquetteMk P b = p := by
    intro p hp
    exact matchingCylinderBoundary_localCover P D γ.filling hbufferγ hfillcoverγ p hp
  have hcoverδ : ∀ p ∈ matchingCylinderBoundary P δ.filling,
      ∃ b ∈ matchingCylinderLocalBondSet D, matchingCylinderPlaquetteMk P b = p := by
    intro p hp
    exact matchingCylinderBoundary_localCover P D δ.filling hbufferδ hfillcoverδ p hp
  have hboundaryγ := matchingCylinderContour_localPlanarLift_boundarySet_eq
    P D γ hGraph hbufferγ hfillcoverγ
  have hboundaryδ := matchingCylinderContour_localPlanarLift_boundarySet_eq
    P D δ hGraph hbufferδ hfillcoverδ
  have hplanarToQuotientγ (b : Bond)
      (hb : b ∈ planarFillingBoundary γp.filling) :
      b ∈ matchingCylinderLocalBondSet D ∧
        matchingCylinderPlaquetteMk P b ∈ matchingCylinderBoundary P γ.filling := by
    have hblocal : b ∈ matchingCylinderLocalBondSet D := by
      exact planarFillingBoundary_subset_localBondSet_of_buffer D γp hlocalγ hb
    have hexact := matchingCylinderLocalFillingLift_boundary_exact P D γ.filling hbufferγ b
    have hbLift : b ∈ planarFillingBoundary
        (matchingCylinderLocalFillingLift P D γ.filling) := by
      rw [← matchingCylinderContour_localPlanarLift_filling P D γ hGraph
        hbufferγ hfillcoverγ]
      exact hb
    exact ⟨hblocal, (hexact.mp hbLift).2⟩
  have hplanarToQuotientδ (b : Bond)
      (hb : b ∈ planarFillingBoundary δp.filling) :
      b ∈ matchingCylinderLocalBondSet D ∧
        matchingCylinderPlaquetteMk P b ∈ matchingCylinderBoundary P δ.filling := by
    have hblocal : b ∈ matchingCylinderLocalBondSet D := by
      exact planarFillingBoundary_subset_localBondSet_of_buffer D δp hlocalδ hb
    have hexact := matchingCylinderLocalFillingLift_boundary_exact P D δ.filling hbufferδ b
    have hbLift : b ∈ planarFillingBoundary
        (matchingCylinderLocalFillingLift P D δ.filling) := by
      rw [← matchingCylinderContour_localPlanarLift_filling P D δ hGraph
        hbufferδ hfillcoverδ]
      exact hb
    exact ⟨hblocal, (hexact.mp hbLift).2⟩
  constructor
  · rintro ⟨p, hp, q, hq, hrel⟩
    obtain ⟨b, hbLocal, hbp⟩ := hcoverγ p hp
    obtain ⟨b', hb'Local, hb'q⟩ := hcoverδ q hq
    have hbPlanar : b ∈ planarFillingBoundary γp.filling := by
      have hexact := matchingCylinderLocalFillingLift_boundary_exact P D γ.filling hbufferγ b
      have hqB : matchingCylinderPlaquetteMk P b ∈ matchingCylinderBoundary P γ.filling := by
        rw [hbp]
        exact hp
      have hbLift := hexact.mpr ⟨hbLocal, hqB⟩
      rw [← matchingCylinderContour_localPlanarLift_filling P D γ hGraph
        hbufferγ hfillcoverγ] at hbLift
      exact hbLift
    have hb'Planar : b' ∈ planarFillingBoundary δp.filling := by
      have hexact := matchingCylinderLocalFillingLift_boundary_exact P D δ.filling hbufferδ b'
      have hqB : matchingCylinderPlaquetteMk P b' ∈ matchingCylinderBoundary P δ.filling := by
        rw [hb'q]
        exact hq
      have hbLift := hexact.mpr ⟨hb'Local, hqB⟩
      rw [← matchingCylinderContour_localPlanarLift_filling P D δ hGraph
        hbufferδ hfillcoverδ] at hbLift
      exact hbLift
    refine ⟨b, hbPlanar, b', hb'Planar, ?_⟩
    rcases hrel with heq | hadj
    · left
      have hproj : MatchingCylinder.project (matchingPeriodLattice P) b =
          MatchingCylinder.project (matchingPeriodLattice P) b' := by
        change matchingCylinderPlaquetteMk P b = matchingCylinderPlaquetteMk P b'
        rw [hbp, hb'q, heq]
      have hbG : b ∈ contourKernelLocalBonds (D : Set Cube) :=
        (mem_matchingCylinderLocalBondSet_iff D b).mp hbLocal |>.1
      have hb'G : b' ∈ contourKernelLocalBonds (D : Set Cube) :=
        (mem_matchingCylinderLocalBondSet_iff D b').mp hb'Local |>.1
      exact hGraph.1 hbG hb'G hproj
    · right
      have hqAdj : MatchingCylinder.Adjacent (matchingPeriodLattice P)
          (MatchingCylinder.project (matchingPeriodLattice P) b)
          (MatchingCylinder.project (matchingPeriodLattice P) b') := by
        have hgraphAdj : (matchingCylinderPlaquetteGraph P).Adj
            (matchingCylinderPlaquetteMk P b) (matchingCylinderPlaquetteMk P b') := by
          simpa [hbp, hb'q] using hadj
        exact matchingCylinderGraphAdj_toAdjacent_localLift P hgraphAdj
      have hbG : b ∈ contourKernelLocalBonds (D : Set Cube) :=
        (mem_matchingCylinderLocalBondSet_iff D b).mp hbLocal |>.1
      have hb'G : b' ∈ contourKernelLocalBonds (D : Set Cube) :=
        (mem_matchingCylinderLocalBondSet_iff D b').mp hb'Local |>.1
      exact planarPlaquetteAdj_to_graphAdj_localLift
        ((hGraph.2 b b' hbG hb'G).mp hqAdj)
  · rintro ⟨b, hb, b', hb', hrel⟩
    obtain ⟨hbLocal, hbp⟩ := hplanarToQuotientγ b hb
    obtain ⟨hb'Local, hb'q⟩ := hplanarToQuotientδ b' hb'
    refine ⟨matchingCylinderPlaquetteMk P b, hbp,
      matchingCylinderPlaquetteMk P b', hb'q, ?_⟩
    rcases hrel with heq | hadj
    · exact Or.inl (by simpa [heq])
    · have hbG : b ∈ contourKernelLocalBonds (D : Set Cube) :=
        (mem_matchingCylinderLocalBondSet_iff D b).mp hbLocal |>.1
      have hb'G : b' ∈ contourKernelLocalBonds (D : Set Cube) :=
        (mem_matchingCylinderLocalBondSet_iff D b').mp hb'Local |>.1
      have hplaquetteAdj := planarGraphAdj_to_plaquetteAdj_localLift hadj
      have hqAdj := (hGraph.2 b b' hbG hb'G).mpr hplaquetteAdj
      have hne : MatchingCylinder.project (matchingPeriodLattice P) b ≠
          MatchingCylinder.project (matchingPeriodLattice P) b' := by
        intro he
        have hbEq := hGraph.1 hbG hb'G he
        exact hplaquetteAdj.1 hbEq
      right
      change (matchingCylinderPlaquetteGraph P).Adj
        (matchingCylinderPlaquetteMk P b) (matchingCylinderPlaquetteMk P b')
      change MatchingCylinder.project (matchingPeriodLattice P) b ≠
        MatchingCylinder.project (matchingPeriodLattice P) b' ∧ _
      exact ⟨hne, Or.inl hqAdj⟩

/-- Carrier of quotient contours whose filled cubes and one-cell neighborhoods are retained. -/
abbrev MatchingCylinderLocalContourCarrier
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L) (D : Finset Cube) :=
  {γ : MatchingCylinderContour P // matchingCylinderContour_localBuffer P D γ}

/-- Carrier of planar contours whose filled cubes and one-cell neighborhoods are retained. -/
abbrev PlanarLocalContourCarrier (D : Finset Cube) :=
  {γ : PlanarContour // planarContour_localBuffer D γ}

/-- The hard-core gas on the confined quotient contour carrier. -/
def matchingCylinderLocalContourGas
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L) (D : Finset Cube) :
    ContourGasCarrier where
  Carrier := MatchingCylinderLocalContourCarrier P D
  compatible γ δ := ¬ matchingCylinderContoursIncompatible γ.1 δ.1
  compatible_symm := by
    intro γ δ h hbad
    apply h
    rcases hbad with ⟨p, hp, q, hq, hrel⟩
    refine ⟨q, hq, p, hp, ?_⟩
    rcases hrel with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr ((matchingCylinderPlaquetteGraph P).adj_symm hadj)

/-- The hard-core gas on the confined planar contour carrier. -/
def planarLocalContourGas (D : Finset Cube) : ContourGasCarrier where
  Carrier := PlanarLocalContourCarrier D
  compatible γ δ := ¬ planarContourIncompatible γ.1 δ.1
  compatible_symm := by
    intro γ δ h hbad
    apply h
    rcases hbad with ⟨p, hp, q, hq, hrel⟩
    refine ⟨q, hq, p, hp, ?_⟩
    rcases hrel with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr (planarPlaquetteGraph.adj_symm hadj)

/-- Quotient Boltzmann activity on the confined carrier. -/
def matchingCylinderLocalContourActivity
    {L : AddSubgroup HexCoord} (β : ℝ)
    {P : PeriodicHoneycombMatching L} {D : Finset Cube}
    (γ : MatchingCylinderLocalContourCarrier P D) : NNReal :=
  ⟨Real.exp (-β * (matchingCylinderContourSize γ.1 : ℝ)), by positivity⟩

/-- Planar Boltzmann activity on the confined carrier. -/
def planarLocalContourActivity (β : ℝ) {D : Finset Cube}
    (γ : PlanarLocalContourCarrier D) : NNReal :=
  ⟨Real.exp (-β * (planarContourSize γ.1 : ℝ)), by positivity⟩

theorem planarLocalContourCarrier_finite (D : Finset Cube) :
    Finite (PlanarLocalContourCarrier D) := by
  let f : PlanarLocalContourCarrier D →
      {γ : PlanarContour // γ ∈ planarContoursSupportedIn D} := fun γ =>
    ⟨γ.1, by
      intro x hx
      exact (γ.2 x hx).1⟩
  have hf : Function.Injective f := by
    intro γ δ h
    apply Subtype.ext
    exact congrArg
      (fun x : {γ : PlanarContour // γ ∈ planarContoursSupportedIn D} => x.1) h
  letI : Finite {γ : PlanarContour // γ ∈ planarContoursSupportedIn D} :=
    planarContoursSupportedIn_finite D
  exact Finite.of_injective f hf

/-- The carrier equivalence sends each confined quotient contour to the unique lift specified by
the buffer and support-cover data. -/
theorem matchingCylinderLocalContourPlanarEquiv_apply_val
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (γ : MatchingCylinderLocalContourCarrier P D) :
    (matchingCylinderLocalContourPlanarEquiv P D hGraph γ).1 =
      matchingCylinderContour_localPlanarLift P D γ.1 hGraph
        (matchingCylinderContour_localBuffer_data P D γ.1 hGraph γ.2).1
        (matchingCylinderContour_localBuffer_data P D γ.1 hGraph γ.2).2 := by
  rfl

/-- Under the graph embedding, the two confined carriers have the same incompatibility relation
and Boltzmann activity. This is the concrete input that identifies their restricted gas laws. -/
theorem matchingCylinderLocalContourPlanarEquiv_gasData
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube)) :
    let e := matchingCylinderLocalContourPlanarEquiv P D hGraph
    (∀ γ δ, ContourGas.Compatible (matchingCylinderLocalContourGas P D) γ δ ↔
      ContourGas.Compatible (planarLocalContourGas D) (e γ) (e δ)) ∧
    (∀ (β : ℝ) γ,
      matchingCylinderLocalContourActivity β γ = planarLocalContourActivity β (e γ)) := by
  change
    (∀ (γ δ : MatchingCylinderLocalContourCarrier P D),
      (¬ matchingCylinderContoursIncompatible γ.1 δ.1) ↔
        (¬ planarContourIncompatible
          ((matchingCylinderLocalContourPlanarEquiv P D hGraph γ).1)
          ((matchingCylinderLocalContourPlanarEquiv P D hGraph δ).1))) ∧
    (∀ (β : ℝ) (γ : MatchingCylinderLocalContourCarrier P D),
      matchingCylinderLocalContourActivity β γ =
        planarLocalContourActivity β (matchingCylinderLocalContourPlanarEquiv P D hGraph γ))
  let e := matchingCylinderLocalContourPlanarEquiv P D hGraph
  constructor
  · intro γ δ
    have hγ := matchingCylinderContour_localBuffer_data P D γ.1 hGraph γ.2
    have hδ := matchingCylinderContour_localBuffer_data P D δ.1 hGraph δ.2
    rw [matchingCylinderLocalContourPlanarEquiv_apply_val P D hGraph γ,
      matchingCylinderLocalContourPlanarEquiv_apply_val P D hGraph δ]
    rw [matchingCylinderContoursIncompatible_iff_localPlanarLift
      P D hGraph γ.1 δ.1 hγ.1 hγ.2 hδ.1 hδ.2]
  · intro β γ
    have hγ := matchingCylinderContour_localBuffer_data P D γ.1 hGraph γ.2
    have hsize : planarContourSize (e γ).1 = matchingCylinderContourSize γ.1 := by
      rw [matchingCylinderLocalContourPlanarEquiv_apply_val P D hGraph γ]
      exact matchingCylinderContour_localPlanarLift_size
        P D γ.1 hGraph hγ.1 hγ.2
    apply Subtype.ext
    change Real.exp (-β * (matchingCylinderContourSize γ.1 : ℝ)) =
      Real.exp (-β * (planarContourSize (e γ).1 : ℝ))
    rw [hsize]

/-- The plaquettes across which a fixed quotient reference spin changes. -/
@[expose] def matchingCylinderReferenceDisagreement
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (reference : MatchingCylinderCube P → Bool) :
    Set (MatchingCylinderPlaquette P) :=
  {p | reference p.1 ≠
    reference (p.1 + QuotientAddGroup.mk (TiltedIsing.unitVec p.2))}

/-- Fixed-reference compatibility inside a retained region. The reference is tested only on
disagreement plaquettes represented by bonds in `D`, its declared local domain. -/
@[expose] def matchingCylinderContourCompatibleWithLocalReference
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (reference : MatchingCylinderCube P → Bool)
    (γ : MatchingCylinderContour P) : Prop :=
  ¬ ∃ p ∈ matchingCylinderBoundary P γ.filling,
    ∃ b ∈ matchingCylinderLocalBondSet D,
      matchingCylinderPlaquetteMk P b ∈ matchingCylinderReferenceDisagreement P reference ∧
        (p = matchingCylinderPlaquetteMk P b ∨
          (matchingCylinderPlaquetteGraph P).Adj p (matchingCylinderPlaquetteMk P b))

/-- Planar fixed-reference compatibility on the same retained bond domain. -/
@[expose] def planarContourCompatibleWithLocalReference
    (D : Finset Cube) (reference : Cube → Bool) (γ : PlanarContour) : Prop :=
  ¬ ∃ b ∈ planarFillingBoundary γ.filling,
    ∃ b' ∈ matchingCylinderLocalBondSet D,
      b' ∈ fullLatticeReferenceDisagreement reference ∧
        (b = b' ∨ TiltedIsing.PlaquetteAdj b b')

/-- The graph embedding transports the fixed-reference filter on the retained region. -/
theorem matchingCylinderContourCompatibleWithLocalReference_iff_localPlanarLift
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (γ : MatchingCylinderContour P)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (hbuffer : ∀ x ∈ D, γ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧
        x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, γ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q)
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D,
      reference x = referenceQ (QuotientAddGroup.mk x)) :
    matchingCylinderContourCompatibleWithLocalReference P D referenceQ γ ↔
      planarContourCompatibleWithLocalReference D reference
        (matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover) := by
  classical
  letI : DecidableEq (MatchingCylinderPlaquette P) :=
    matchingCylinderPlaquetteDecidableEq P
  let γp := matchingCylinderContour_localPlanarLift P D γ hGraph hbuffer hfillcover
  have hboundary := matchingCylinderContour_localPlanarLift_boundarySet_eq
    P D γ hGraph hbuffer hfillcover
  have hreference (b : Bond) (hb : b ∈ matchingCylinderLocalBondSet D) :
      b ∈ fullLatticeReferenceDisagreement reference ↔
        matchingCylinderPlaquetteMk P b ∈
          matchingCylinderReferenceDisagreement P referenceQ := by
    have hend := (mem_matchingCylinderLocalBondSet_iff D b).mp hb
    simp only [fullLatticeReferenceDisagreement, matchingCylinderReferenceDisagreement,
      Set.mem_setOf_eq, matchingCylinderPlaquetteMk]
    rw [href b.1 hend.1, href (b.1 + TiltedIsing.unitVec b.2) hend.2]
    simp [QuotientAddGroup.mk_add]
  constructor
  · intro hcompat hbad
    apply hcompat
    obtain ⟨b, hb, b', hb', hdis, hrel⟩ := hbad
    have hbFilter : b ∈ (matchingCylinderLocalBoundaryBondSet P D
        γ.boundary_finite.toFinset : Set Bond) := by
      rw [← hboundary]
      exact hb
    have hbParts : b ∈ matchingCylinderLocalBondSet D ∧
        matchingCylinderPlaquetteMk P b ∈ γ.boundary_finite.toFinset := by
      simpa [matchingCylinderLocalBoundaryBondSet] using hbFilter
    have hbLocal : b ∈ matchingCylinderLocalBondSet D := hbParts.1
    have hbQ : matchingCylinderPlaquetteMk P b ∈
        matchingCylinderBoundary P γ.filling := by
      exact γ.boundary_finite.mem_toFinset.mp hbParts.2
    have hbGraph : b ∈ contourKernelLocalBonds (D : Set Cube) :=
      (mem_matchingCylinderLocalBondSet_iff D b).mp hbLocal |>.1
    have hb'Graph : b' ∈ contourKernelLocalBonds (D : Set Cube) :=
      (mem_matchingCylinderLocalBondSet_iff D b').mp hb' |>.1
    have hdisQ := (hreference b' hb').mp hdis
    have hrelQ :
        matchingCylinderPlaquetteMk P b = matchingCylinderPlaquetteMk P b' ∨
          (matchingCylinderPlaquetteGraph P).Adj
            (matchingCylinderPlaquetteMk P b) (matchingCylinderPlaquetteMk P b') := by
      rcases hrel with heq | hadj
      · exact Or.inl (congrArg (matchingCylinderPlaquetteMk P) heq)
      · have hqAdj := (hGraph.2 b b' hbGraph hb'Graph).mpr hadj
        have hquotPlaquetteAdj : matchingCylinderPlaquetteAdj P
            (matchingCylinderPlaquetteMk P b) (matchingCylinderPlaquetteMk P b') := by
          rcases hqAdj with ⟨u, v, hu, hv, huv⟩
          refine ⟨u, v, ?_, ?_, huv⟩
          · simpa [matchingCylinderPlaquetteMk, MatchingCylinder.project] using hu
          · simpa [matchingCylinderPlaquetteMk, MatchingCylinder.project] using hv
        have hneq : matchingCylinderPlaquetteMk P b ≠
            matchingCylinderPlaquetteMk P b' := by
          intro hproj
          exact hadj.1 (hGraph.1 hbGraph hb'Graph hproj)
        have hgraphAdj : (matchingCylinderPlaquetteGraph P).Adj
            (matchingCylinderPlaquetteMk P b) (matchingCylinderPlaquetteMk P b') := by
          change matchingCylinderPlaquetteMk P b ≠ matchingCylinderPlaquetteMk P b' ∧
            (matchingCylinderPlaquetteAdj P (matchingCylinderPlaquetteMk P b)
              (matchingCylinderPlaquetteMk P b') ∨ _)
          exact ⟨hneq, Or.inl hquotPlaquetteAdj⟩
        exact Or.inr hgraphAdj
    exact ⟨matchingCylinderPlaquetteMk P b, hbQ, b', hb', hdisQ, hrelQ⟩
  · intro hcompat hbad
    apply hcompat
    obtain ⟨p, hp, b', hb', hdis, hrel⟩ := hbad
    obtain ⟨b, hb, hbp⟩ :=
      matchingCylinderBoundary_localCover P D γ.filling hbuffer hfillcover p hp
    have hbBoundary : b ∈ planarFillingBoundary γp.filling := by
      rw [hboundary]
      apply Finset.mem_filter.mpr
      exact ⟨hb, by rw [hbp]; exact γ.boundary_finite.mem_toFinset.mpr hp⟩
    have hbLocal : b ∈ matchingCylinderLocalBondSet D := hb
    have hbGraph : b ∈ contourKernelLocalBonds (D : Set Cube) :=
      (mem_matchingCylinderLocalBondSet_iff D b).mp hbLocal |>.1
    have hb'Graph : b' ∈ contourKernelLocalBonds (D : Set Cube) :=
      (mem_matchingCylinderLocalBondSet_iff D b').mp hb' |>.1
    have hdisPlanar := (hreference b' hb').mpr hdis
    have hrelPlanar : b = b' ∨ TiltedIsing.PlaquetteAdj b b' := by
      rcases hrel with heq | hadj
      · left
        have hproj : MatchingCylinder.project (matchingPeriodLattice P) b =
            MatchingCylinder.project (matchingPeriodLattice P) b' := by
          change matchingCylinderPlaquetteMk P b = matchingCylinderPlaquetteMk P b'
          rw [hbp, heq]
        exact hGraph.1 hbGraph hb'Graph hproj
      · right
        have hgraphAdj : (matchingCylinderPlaquetteGraph P).Adj
            (matchingCylinderPlaquetteMk P b) (matchingCylinderPlaquetteMk P b') := by
          rw [hbp]
          exact hadj
        have hqAdj := matchingCylinderGraphAdj_toAdjacent_localLift P hgraphAdj
        exact (hGraph.2 b b' hbGraph hb'Graph).mp hqAdj
    exact ⟨b, hbBoundary, b', hb', hdisPlanar, hrelPlanar⟩

/-- The confined quotient carrier after imposing the fixed-reference compatibility filter. -/
abbrev MatchingCylinderFixedReferenceLocalContourCarrier
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool) :=
  {γ : MatchingCylinderLocalContourCarrier P D //
    matchingCylinderContourCompatibleWithLocalReference P D referenceQ γ.1}

/-- The planar fixed-reference restricted carrier corresponding to
`MatchingCylinderFixedReferenceLocalContourCarrier`. -/
abbrev PlanarFixedReferenceLocalContourCarrier
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool) :=
  {γ : PlanarLocalContourCarrier D //
    planarContourCompatibleWithLocalReference D reference γ.1}

/-- The contour lift restricted to the actual fixed-reference compatibility filters. -/
noncomputable def matchingCylinderLocalFixedReferenceContourEquiv
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D,
      reference x = referenceQ (QuotientAddGroup.mk x)) :
    MatchingCylinderFixedReferenceLocalContourCarrier P D hGraph reference referenceQ ≃
      PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ := by
  let e := matchingCylinderLocalContourPlanarEquiv P D hGraph
  refine
    { toFun := fun γ => by
        refine ⟨e γ.1, ?_⟩
        · have hdata := matchingCylinderContour_localBuffer_data
            P D γ.1.1 hGraph γ.1.2
          exact (matchingCylinderContourCompatibleWithLocalReference_iff_localPlanarLift
            P D γ.1.1 hGraph hdata.1 hdata.2 reference referenceQ href).mp γ.2
      invFun := fun γ : PlanarFixedReferenceLocalContourCarrier
          P D hGraph reference referenceQ => by
        refine ⟨e.symm γ.1, ?_⟩
        · have hdata := matchingCylinderContour_localBuffer_data
            P D (e.symm γ.1).1 hGraph (e.symm γ.1).2
          have hLiftEq :
              matchingCylinderContour_localPlanarLift P D (e.symm γ.1).1 hGraph
                hdata.1 hdata.2 = γ.1.1 := by
            calc
              _ = (matchingCylinderLocalContourPlanarEquiv P D hGraph
                    (e.symm γ.1)).1 := by
                symm
                exact matchingCylinderLocalContourPlanarEquiv_apply_val
                  P D hGraph (e.symm γ.1)
              _ = γ.1.1 := congrArg Subtype.val (e.apply_symm_apply γ.1)
          have hPcompatLift :
              planarContourCompatibleWithLocalReference D reference
                (matchingCylinderContour_localPlanarLift P D (e.symm γ.1).1 hGraph
                  hdata.1 hdata.2) := by
            rw [hLiftEq]
            exact γ.2
          exact (matchingCylinderContourCompatibleWithLocalReference_iff_localPlanarLift
            P D (e.symm γ.1).1 hGraph hdata.1 hdata.2
            reference referenceQ href).mpr hPcompatLift
      left_inv := by
        intro γ
        apply Subtype.ext
        exact e.left_inv γ.1
      right_inv := by
        intro γ
        apply Subtype.ext
        exact e.apply_symm_apply γ.1 }

/-- The fixed-reference quotient gas on the confined carrier. -/
def matchingCylinderFixedReferenceLocalContourGas
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool) :
    ContourGasCarrier where
  Carrier := MatchingCylinderFixedReferenceLocalContourCarrier P D hGraph reference referenceQ
  compatible γ δ := ¬ matchingCylinderContoursIncompatible γ.1.1 δ.1.1
  compatible_symm := by
    intro γ δ h hbad
    apply h
    rcases hbad with ⟨p, hp, q, hq, hrel⟩
    refine ⟨q, hq, p, hp, ?_⟩
    rcases hrel with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr ((matchingCylinderPlaquetteGraph P).adj_symm hadj)

/-- The planar fixed-reference gas on the confined carrier. -/
def planarFixedReferenceLocalContourGas
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool) :
    ContourGasCarrier where
  Carrier := PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ
  compatible γ δ := ¬ planarContourIncompatible γ.1.1 δ.1.1
  compatible_symm := by
    intro γ δ h hbad
    apply h
    rcases hbad with ⟨p, hp, q, hq, hrel⟩
    refine ⟨q, hq, p, hp, ?_⟩
    rcases hrel with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr (planarPlaquetteGraph.adj_symm hadj)

/-- Fixed-reference activity on each confined carrier. -/
def matchingCylinderFixedReferenceLocalContourActivity
    {L : AddSubgroup HexCoord} (β : ℝ)
    {P : PeriodicHoneycombMatching L} {D : Finset Cube}
    {hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube)}
    {reference : Cube → Bool} {referenceQ : MatchingCylinderCube P → Bool}
    (γ : MatchingCylinderFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) : NNReal :=
  matchingCylinderLocalContourActivity β γ.1

def planarFixedReferenceLocalContourActivity
    {L : AddSubgroup HexCoord} (β : ℝ)
    {P : PeriodicHoneycombMatching L} {D : Finset Cube}
    {hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube)}
    {reference : Cube → Bool} {referenceQ : MatchingCylinderCube P → Bool}
    (γ : PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) : NNReal :=
  planarLocalContourActivity β γ.1

/-- The fixed-reference filter preserves hard-core compatibility and activity under the local
quotient lift. -/
theorem matchingCylinderLocalFixedReferenceContourEquiv_gasData
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D,
      reference x = referenceQ (QuotientAddGroup.mk x)) :
    let e := matchingCylinderLocalFixedReferenceContourEquiv
      P D hGraph reference referenceQ href
    (∀ γ δ, ContourGas.Compatible
      (matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ) γ δ ↔
        ContourGas.Compatible
          (planarFixedReferenceLocalContourGas P D hGraph reference referenceQ) (e γ) (e δ)) ∧
    (∀ (β : ℝ) γ,
      matchingCylinderFixedReferenceLocalContourActivity β γ =
        planarFixedReferenceLocalContourActivity β (e γ)) := by
  let e := matchingCylinderLocalFixedReferenceContourEquiv
    P D hGraph reference referenceQ href
  have happly (γ : MatchingCylinderFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ) :
      (e γ).1 = matchingCylinderLocalContourPlanarEquiv P D hGraph γ.1 := rfl
  have hdata := matchingCylinderLocalContourPlanarEquiv_gasData P D hGraph
  constructor
  · intro γ δ
    change (¬ matchingCylinderContoursIncompatible γ.1.1 δ.1.1) ↔
      (¬ planarContourIncompatible (e γ).1.1 (e δ).1.1)
    rw [happly γ, happly δ]
    exact hdata.1 γ.1 δ.1
  · intro β γ
    change matchingCylinderLocalContourActivity β γ.1 =
      planarLocalContourActivity β (e γ).1
    rw [happly γ]
    exact hdata.2 β γ.1

/-- The partition functions of the quotient and planar fixed-reference restricted gases agree. -/
theorem matchingCylinderLocalFixedReferenceContour_partition_eq_planar
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D,
      reference x = referenceQ (QuotientAddGroup.mk x)) (β : ℝ) :
    let e := matchingCylinderLocalFixedReferenceContourEquiv
      P D hGraph reference referenceQ href
    ContourGas.partition (G := matchingCylinderFixedReferenceLocalContourGas
      P D hGraph reference referenceQ)
        (matchingCylinderFixedReferenceLocalContourActivity
          (β := β) (P := P) (D := D) (hGraph := hGraph)
          (reference := reference) (referenceQ := referenceQ)) Set.univ =
    ContourGas.partition (G := planarFixedReferenceLocalContourGas
      P D hGraph reference referenceQ)
        (planarFixedReferenceLocalContourActivity
          (β := β) (P := P) (D := D) (hGraph := hGraph)
          (reference := reference) (referenceQ := referenceQ)) Set.univ := by
  dsimp
  let e := matchingCylinderLocalFixedReferenceContourEquiv
    P D hGraph reference referenceQ href
  have hdata := matchingCylinderLocalFixedReferenceContourEquiv_gasData
    P D hGraph reference referenceQ href
  exact contourGas_partition_eq_of_equiv
    (G := matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ)
    (H := planarFixedReferenceLocalContourGas P D hGraph reference referenceQ) e
    (by intro γ; exact Iff.rfl)
    hdata.1
    (fun γ : MatchingCylinderFixedReferenceLocalContourCarrier
        P D hGraph reference referenceQ =>
      matchingCylinderFixedReferenceLocalContourActivity
        (β := β) (P := P) (D := D) (hGraph := hGraph)
        (reference := reference) (referenceQ := referenceQ) γ)
    (fun γ : PlanarFixedReferenceLocalContourCarrier
        P D hGraph reference referenceQ =>
      planarFixedReferenceLocalContourActivity
        (β := β) (P := P) (D := D) (hGraph := hGraph)
        (reference := reference) (referenceQ := referenceQ) γ)
    (hdata.2 β)

/-- Local gas transport gives equality of the restricted partition functions, hence of their
normalized restricted contour laws after applying the carrier equivalence. -/
theorem matchingCylinderLocalContour_partition_eq_planar
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (β : ℝ) :
    let e := matchingCylinderLocalContourPlanarEquiv P D hGraph
    ContourGas.partition (G := matchingCylinderLocalContourGas P D)
      (matchingCylinderLocalContourActivity β) Set.univ =
    ContourGas.partition (G := planarLocalContourGas D)
      (planarLocalContourActivity β) Set.univ := by
  dsimp
  let e := matchingCylinderLocalContourPlanarEquiv P D hGraph
  have hdata := matchingCylinderLocalContourPlanarEquiv_gasData P D hGraph
  exact contourGas_partition_eq_of_equiv
    (G := matchingCylinderLocalContourGas P D)
    (H := planarLocalContourGas D) e
    (by intro γ; exact Iff.rfl)
    hdata.1
    (matchingCylinderLocalContourActivity β)
    (planarLocalContourActivity β)
    (hdata.2 β)

/-- Finset of all contours in a confined quotient carrier. -/
noncomputable def matchingCylinderLocalContourCarrierFinset
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube)) :
    Finset (MatchingCylinderLocalContourCarrier P D) := by
  letI : Finite (PlanarLocalContourCarrier D) := planarLocalContourCarrier_finite D
  letI : Fintype (PlanarLocalContourCarrier D) := Fintype.ofFinite _
  let e := matchingCylinderLocalContourPlanarEquiv P D hGraph
  letI : Finite (MatchingCylinderLocalContourCarrier P D) :=
    Finite.of_injective e e.injective
  letI : Fintype (MatchingCylinderLocalContourCarrier P D) := Fintype.ofFinite _
  exact Finset.univ

/-- Finset of all contours in a confined planar carrier. -/
noncomputable def planarLocalContourCarrierFinset (D : Finset Cube) :
    Finset (PlanarLocalContourCarrier D) := by
  letI : Finite (PlanarLocalContourCarrier D) := planarLocalContourCarrier_finite D
  letI : Fintype (PlanarLocalContourCarrier D) := Fintype.ofFinite _
  exact Finset.univ

@[simp] theorem mem_matchingCylinderLocalContourCarrierFinset
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (γ : MatchingCylinderLocalContourCarrier P D) :
    γ ∈ matchingCylinderLocalContourCarrierFinset P D hGraph := by
  classical
  unfold matchingCylinderLocalContourCarrierFinset
  simp

@[simp] theorem mem_planarLocalContourCarrierFinset
    (D : Finset Cube) (γ : PlanarLocalContourCarrier D) :
    γ ∈ planarLocalContourCarrierFinset D := by
  classical
  unfold planarLocalContourCarrierFinset
  simp

/-- An equivalence preserving hard-core compatibility and activities pushes one normalized
restricted contour-gas law to the other. -/
theorem contourGas_lawPMF_map_eq_of_equiv
    {G H : ContourGasCarrier} (e : G.Carrier ≃ H.Carrier)
    {L : Set G.Carrier} {M : Set H.Carrier}
    (hallowed : ∀ x, x ∈ L ↔ e x ∈ M)
    (hcompatible : ∀ x y, ContourGas.Compatible G x y ↔
      ContourGas.Compatible H (e x) (e y))
    (z : G.Carrier → NNReal) (w : H.Carrier → NNReal)
    (hactivity : ∀ x, z x = w (e x))
    (π : ContourGas.Law z L) (ρ : ContourGas.Law w M) :
    (ContourGas.lawPMF π).map (gasAllowedFamilyEquiv e hallowed hcompatible) =
      ContourGas.lawPMF ρ := by
  classical
  let E := gasAllowedFamilyEquiv e hallowed hcompatible
  let wα : ContourGas.GasAllowedFamily (G := G) L → ENNReal :=
    fun F => ContourGas.familyWeight G z F.val
  let wβ : ContourGas.GasAllowedFamily (G := H) M → ENNReal :=
    fun F => ContourGas.familyWeight H w F.val
  have hweight : ∀ F, wα F = wβ (E F) := by
    intro F
    simp [wα, wβ, E, ContourGas.familyWeight, gasAllowedFamilyEquiv,
      Equiv.finsetCongr_apply, Finset.prod_map, hactivity]
  have hαpos : (∑' F, wα F) ≠ 0 := by
    simpa [wα, ContourGas.partition] using ContourGas.partition_ne_zero z L
  have hαtop : (∑' F, wα F) ≠ ⊤ := by
    simpa [wα, ContourGas.partition] using π.partition_ne_top
  have hβpos : (∑' F, wβ F) ≠ 0 := by
    simpa [wβ, ContourGas.partition] using ContourGas.partition_ne_zero w M
  have hβtop : (∑' F, wβ F) ≠ ⊤ := by
    simpa [wβ, ContourGas.partition] using ρ.partition_ne_top
  have hnorm := TiltedIsing.Impl.Hmsos.normalizedMarkedLaw_map_eq_of_equiv
    wα wβ E E id hweight (by intro F; rfl) hαpos hαtop hβpos hβtop
  change (PMF.normalize wα hαpos hαtop).map E =
    PMF.normalize wβ hβpos hβtop
  simpa only [PMF.map_id] using hnorm
/-- Finset of quotient contours after fixed-reference filtering. -/
noncomputable def matchingCylinderFixedReferenceLocalContourCarrierFinset
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D, reference x = referenceQ (QuotientAddGroup.mk x)) :
    Finset (MatchingCylinderFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) := by
  classical
  letI : Finite (PlanarLocalContourCarrier D) := planarLocalContourCarrier_finite D
  letI : Fintype (PlanarLocalContourCarrier D) := Fintype.ofFinite _
  letI : Finite (PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) :=
    Finite.of_injective (fun γ : PlanarFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ => γ.1) Subtype.val_injective
  letI : Fintype (PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) :=
    Fintype.ofFinite _
  let e := matchingCylinderLocalFixedReferenceContourEquiv
    P D hGraph reference referenceQ href
  letI : Finite (MatchingCylinderFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ) := Finite.of_injective e e.injective
  letI : Fintype (MatchingCylinderFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ) := Fintype.ofFinite _
  exact Finset.univ

/-- Finset of planar contours after fixed-reference filtering. -/
noncomputable def planarFixedReferenceLocalContourCarrierFinset
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool) :
    Finset (PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) := by
  classical
  letI : Finite (PlanarLocalContourCarrier D) := planarLocalContourCarrier_finite D
  letI : Fintype (PlanarLocalContourCarrier D) := Fintype.ofFinite _
  letI : Finite (PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) :=
    Finite.of_injective (fun γ : PlanarFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ => γ.1) Subtype.val_injective
  letI : Fintype (PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) :=
    Fintype.ofFinite _
  exact Finset.univ

@[simp] theorem mem_matchingCylinderFixedReferenceLocalContourCarrierFinset
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D, reference x = referenceQ (QuotientAddGroup.mk x))
    (γ : MatchingCylinderFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) :
    γ ∈ matchingCylinderFixedReferenceLocalContourCarrierFinset
      P D hGraph reference referenceQ href := by
  classical
  unfold matchingCylinderFixedReferenceLocalContourCarrierFinset
  simp

@[simp] theorem mem_planarFixedReferenceLocalContourCarrierFinset
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (γ : PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) :
    γ ∈ planarFixedReferenceLocalContourCarrierFinset
      P D hGraph reference referenceQ := by
  classical
  unfold planarFixedReferenceLocalContourCarrierFinset
  simp

/-- The fixed-reference normalized restricted contour laws agree under the lift. -/
theorem matchingCylinderFixedReferenceLocalContour_normalizedLaw_map_eq_planar
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D,
      reference x = referenceQ (QuotientAddGroup.mk x)) (β : ℝ) :
    let e := matchingCylinderLocalFixedReferenceContourEquiv
      P D hGraph reference referenceQ href
    PMF.map
        (gasAllowedFamilyEquiv
          (G := matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ)
          (H := planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
          (L := (matchingCylinderFixedReferenceLocalContourCarrierFinset
            P D hGraph reference referenceQ href :
              Set (MatchingCylinderFixedReferenceLocalContourCarrier
                P D hGraph reference referenceQ)))
          (M := (planarFixedReferenceLocalContourCarrierFinset
            P D hGraph reference referenceQ :
              Set (PlanarFixedReferenceLocalContourCarrier
                P D hGraph reference referenceQ))) e
          (by intro γ; exact ⟨fun _ =>
            mem_planarFixedReferenceLocalContourCarrierFinset
              P D hGraph reference referenceQ (e γ),
            fun _ => mem_matchingCylinderFixedReferenceLocalContourCarrierFinset
              P D hGraph reference referenceQ href γ⟩)
          (matchingCylinderLocalFixedReferenceContourEquiv_gasData
            P D hGraph reference referenceQ href).1 :
          ContourGas.GasAllowedFamily (G :=
            matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ)
              (matchingCylinderFixedReferenceLocalContourCarrierFinset
                P D hGraph reference referenceQ href :
                  Set (MatchingCylinderFixedReferenceLocalContourCarrier
                    P D hGraph reference referenceQ)) ≃
            ContourGas.GasAllowedFamily (G :=
              planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
                (planarFixedReferenceLocalContourCarrierFinset
                  P D hGraph reference referenceQ :
                    Set (PlanarFixedReferenceLocalContourCarrier
                      P D hGraph reference referenceQ)))
        (ContourGas.lawPMF (G :=
          matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ)
          (ContourGas.finiteLaw (G :=
            matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ)
            (matchingCylinderFixedReferenceLocalContourActivity
              (β := β) (P := P) (D := D) (hGraph := hGraph)
              (reference := reference) (referenceQ := referenceQ))
            (matchingCylinderFixedReferenceLocalContourCarrierFinset
              P D hGraph reference referenceQ href))) =
      ContourGas.lawPMF (G :=
        planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
        (ContourGas.finiteLaw (G :=
          planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
          (planarFixedReferenceLocalContourActivity
            (β := β) (P := P) (D := D) (hGraph := hGraph)
            (reference := reference) (referenceQ := referenceQ))
          (planarFixedReferenceLocalContourCarrierFinset
            P D hGraph reference referenceQ)) := by
  classical
  dsimp
  exact contourGas_lawPMF_map_eq_of_equiv
    (G := matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ)
    (H := planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
    (e := matchingCylinderLocalFixedReferenceContourEquiv
      P D hGraph reference referenceQ href)
    (L := (matchingCylinderFixedReferenceLocalContourCarrierFinset
      P D hGraph reference referenceQ href :
        Set (MatchingCylinderFixedReferenceLocalContourCarrier P D hGraph reference referenceQ)))
    (M := (planarFixedReferenceLocalContourCarrierFinset
      P D hGraph reference referenceQ :
        Set (PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ)))
    (by intro γ; exact ⟨fun _ => mem_planarFixedReferenceLocalContourCarrierFinset
        P D hGraph reference referenceQ _,
      fun _ => mem_matchingCylinderFixedReferenceLocalContourCarrierFinset
        P D hGraph reference referenceQ href γ⟩)
    (matchingCylinderLocalFixedReferenceContourEquiv_gasData
      P D hGraph reference referenceQ href).1
    (matchingCylinderFixedReferenceLocalContourActivity
      (β := β) (P := P) (D := D) (hGraph := hGraph)
      (reference := reference) (referenceQ := referenceQ))
    (planarFixedReferenceLocalContourActivity
      (β := β) (P := P) (D := D) (hGraph := hGraph)
      (reference := reference) (referenceQ := referenceQ))
    (by intro γ; exact (matchingCylinderLocalFixedReferenceContourEquiv_gasData
      P D hGraph reference referenceQ href).2 β γ)
    (ContourGas.finiteLaw (G :=
      matchingCylinderFixedReferenceLocalContourGas P D hGraph reference referenceQ)
      (matchingCylinderFixedReferenceLocalContourActivity
        (β := β) (P := P) (D := D) (hGraph := hGraph)
        (reference := reference) (referenceQ := referenceQ))
      (matchingCylinderFixedReferenceLocalContourCarrierFinset
        P D hGraph reference referenceQ href))
    (ContourGas.finiteLaw (G :=
      planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
      (planarFixedReferenceLocalContourActivity
        (β := β) (P := P) (D := D) (hGraph := hGraph)
        (reference := reference) (referenceQ := referenceQ))
      (planarFixedReferenceLocalContourCarrierFinset P D hGraph reference referenceQ))

end TiltedIsing.Impl.Ising
end
