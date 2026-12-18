-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.FillingGeometryPlanar
public import TiltedIsing.Impl.Ising.MatchingCylinderPlaquettes
public import TiltedIsing.Impl.Ising.ContourSwitchLaws

import Mathlib.Tactic

/-! # Local quotient fillings on the planar cover

The first construction in the periodic comparison. A quotient filling
whose lifted support is confined to a finite cube set is extended by zero
outside that set, producing a finite planar filling. The boundary identity
is stated where both endpoints lie in the retained local region.
-/

@[expose] public section
noncomputable section
namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas

local instance matchingCylinderCubeDecidableEq {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) : DecidableEq (MatchingCylinderCube P) :=
  Classical.decEq _

local instance matchingCylinderPlaquetteDecidableEq {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) : DecidableEq (MatchingCylinderPlaquette P) :=
  Classical.decEq _

/-- The planar bonds whose two incident cubes lie in the retained finite set. -/
def matchingCylinderLocalBondSet (D : Finset Cube) : Finset Bond :=
  ((D.product (Finset.univ : Finset (Fin 3))).filter fun b =>
    b.1 + TiltedIsing.unitVec b.2 ∈ D)

theorem mem_matchingCylinderLocalBondSet_iff (D : Finset Cube) (b : Bond) :
    b ∈ matchingCylinderLocalBondSet D ↔
      b.1 ∈ D ∧ b.1 + TiltedIsing.unitVec b.2 ∈ D := by
  simp [matchingCylinderLocalBondSet]

/-- The local planar representatives of a finite quotient plaquette family. -/
def matchingCylinderLocalBoundaryBondSet {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (S : Finset (MatchingCylinderPlaquette P)) : Finset Bond :=
  (matchingCylinderLocalBondSet D).filter fun b => matchingCylinderPlaquetteMk P b ∈ S

/-- Extend a quotient filling by zero outside a chosen local set of planar
cubes (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
@[expose] def matchingCylinderLocalFillingLift
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (τ : MatchingCylinderCube P → Bool) : Cube → Bool :=
  fun x => if x ∈ D then τ (QuotientAddGroup.mk x) else false

/-- The lifted filling is supported on the chosen finite local set. -/
theorem matchingCylinderLocalFillingLift_support_subset
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (τ : MatchingCylinderCube P → Bool) :
    {x | matchingCylinderLocalFillingLift P D τ x = true} ⊆ D := by
  intro x hx
  change x ∈ D
  by_contra hnot
  simp [matchingCylinderLocalFillingLift, hnot] at hx

/-- Thus the locally lifted filling has finite support. -/
theorem matchingCylinderLocalFillingLift_finite
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (τ : MatchingCylinderCube P → Bool) :
    {x | matchingCylinderLocalFillingLift P D τ x = true}.Finite :=
  D.finite_toSet.subset (matchingCylinderLocalFillingLift_support_subset P D τ)

/-- On retained bonds, the planar disagreement boundary is exactly the
quotient disagreement boundary. This is the local boundary part of the
 lift. -/
theorem matchingCylinderLocalFillingLift_boundary_on_region
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (τ : MatchingCylinderCube P → Bool)
    (b : Bond) (hbase : b.1 ∈ D)
    (hhead : b.1 + TiltedIsing.unitVec b.2 ∈ D) :
    b ∈ planarFillingBoundary (matchingCylinderLocalFillingLift P D τ) ↔
      matchingCylinderPlaquetteMk P b ∈ matchingCylinderBoundary P τ := by
  change (matchingCylinderLocalFillingLift P D τ b.1 ≠
      matchingCylinderLocalFillingLift P D τ
        (b.1 + TiltedIsing.unitVec b.2)) ↔ _
  rw [matchingCylinderLocalFillingLift, if_pos hbase,
    matchingCylinderLocalFillingLift, if_pos hhead]
  simp [matchingCylinderPlaquetteMk, matchingCylinderBoundary,
    QuotientAddGroup.mk_add]

/-- A finite buffer around the occupied part prevents the zero extension from introducing a
boundary at the edge of the chosen local section. The hypothesis only concerns retained planar
representatives, as required when the quotient map is injective on the local window. -/
theorem matchingCylinderLocalFillingLift_boundary_exact
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (τ : MatchingCylinderCube P → Bool)
    (hbuffer : ∀ x ∈ D, τ (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
    (b : Bond) :
    b ∈ planarFillingBoundary (matchingCylinderLocalFillingLift P D τ) ↔
      b ∈ matchingCylinderLocalBondSet D ∧
        matchingCylinderPlaquetteMk P b ∈ matchingCylinderBoundary P τ := by
  constructor
  · intro hboundary
    have hdis : matchingCylinderLocalFillingLift P D τ b.1 ≠
        matchingCylinderLocalFillingLift P D τ
          (b.1 + TiltedIsing.unitVec b.2) := hboundary
    by_cases hbase : matchingCylinderLocalFillingLift P D τ b.1 = true
    · have hbaseD : b.1 ∈ D := by
        by_contra hnot
        simp [matchingCylinderLocalFillingLift, hnot] at hbase
      have hτ : τ (QuotientAddGroup.mk b.1) = true := by
        simpa [matchingCylinderLocalFillingLift, hbaseD] using hbase
      have hheadD := (hbuffer b.1 hbaseD hτ b.2).1
      have hquot := (matchingCylinderLocalFillingLift_boundary_on_region P D τ b
        hbaseD hheadD).mp hboundary
      refine ⟨?_, hquot⟩
      exact (mem_matchingCylinderLocalBondSet_iff D b).2 ⟨hbaseD, hheadD⟩
    · have hhead : matchingCylinderLocalFillingLift P D τ
          (b.1 + TiltedIsing.unitVec b.2) = true := by
        have hbaseFalse : matchingCylinderLocalFillingLift P D τ b.1 = false := by
          cases hval : matchingCylinderLocalFillingLift P D τ b.1 <;> simp_all
        cases hval : matchingCylinderLocalFillingLift P D τ
            (b.1 + TiltedIsing.unitVec b.2) with
        | false => exact (hdis (hbaseFalse.trans hval.symm)).elim
        | true => rfl
      have hheadD : b.1 + TiltedIsing.unitVec b.2 ∈ D := by
        by_contra hnot
        simp [matchingCylinderLocalFillingLift, hnot] at hhead
      have hτ : τ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2)) = true := by
        simpa [matchingCylinderLocalFillingLift, hheadD] using hhead
      have hbackD := (hbuffer (b.1 + TiltedIsing.unitVec b.2) hheadD hτ b.2).2
      have hbaseD : b.1 ∈ D := by
        have hback : b.1 + TiltedIsing.unitVec b.2 - TiltedIsing.unitVec b.2 = b.1 := by
          simp
        rw [← hback]
        exact hbackD
      have hquot := (matchingCylinderLocalFillingLift_boundary_on_region P D τ b
        hbaseD hheadD).mp hboundary
      refine ⟨?_, hquot⟩
      exact (mem_matchingCylinderLocalBondSet_iff D b).2 ⟨hbaseD, hheadD⟩
  · rintro ⟨hbLocal, hquot⟩
    have hlocal := (mem_matchingCylinderLocalBondSet_iff D b).1 hbLocal
    exact (matchingCylinderLocalFillingLift_boundary_on_region P D τ b
      hlocal.1 hlocal.2).mpr hquot

/-- Every quotient boundary plaquette has one of its planar representatives in the local section.
The occupied-cube cover and its one-bond buffer provide that representative on either side of
the disagreement. -/
theorem matchingCylinderBoundary_localCover
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (τ : MatchingCylinderCube P → Bool)
    (hbuffer : ∀ x ∈ D, τ (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, τ q = true → ∃ x ∈ D, QuotientAddGroup.mk x = q) :
    ∀ p ∈ matchingCylinderBoundary P τ,
      ∃ b ∈ matchingCylinderLocalBondSet D, matchingCylinderPlaquetteMk P b = p := by
  rintro ⟨q, i⟩ hp
  change τ q ≠ τ (q + QuotientAddGroup.mk (TiltedIsing.unitVec i)) at hp
  cases hbase : τ q with
  | true =>
      obtain ⟨x, hxD, hxq⟩ := hfillcover q hbase
      have hheadD := (hbuffer x hxD (by simpa [hxq] using hbase) i).1
      refine ⟨(x, i), (mem_matchingCylinderLocalBondSet_iff D (x, i)).2 ?_, ?_⟩
      · simpa using ⟨hxD, hheadD⟩
      · exact Prod.ext hxq rfl
  | false =>
      have hend : τ (q + QuotientAddGroup.mk (TiltedIsing.unitVec i)) = true := by
        cases hval : τ (q + QuotientAddGroup.mk (TiltedIsing.unitVec i)) with
        | false => exact (hp (by rw [hbase, hval])).elim
        | true => rfl
      obtain ⟨x, hxD, hxq⟩ := hfillcover
        (q + QuotientAddGroup.mk (TiltedIsing.unitVec i)) hend
      have hτx : τ (QuotientAddGroup.mk x) = true := by rw [hxq]; exact hend
      have hbaseD := (hbuffer x hxD hτx i).2
      have hheadD : (x - TiltedIsing.unitVec i) + TiltedIsing.unitVec i ∈ D := by
        simpa using hxD
      have hqbase : QuotientAddGroup.mk (x - TiltedIsing.unitVec i) = q := by
        calc
          QuotientAddGroup.mk (x - TiltedIsing.unitVec i) =
              QuotientAddGroup.mk x - QuotientAddGroup.mk (TiltedIsing.unitVec i) := by
                rw [QuotientAddGroup.mk_sub]
          _ = (q + QuotientAddGroup.mk (TiltedIsing.unitVec i)) -
                QuotientAddGroup.mk (TiltedIsing.unitVec i) := by rw [hxq]
          _ = q := by abel
      refine ⟨(x - TiltedIsing.unitVec i, i),
        (mem_matchingCylinderLocalBondSet_iff D (x - TiltedIsing.unitVec i, i)).2 ?_, ?_⟩
      · exact ⟨hbaseD, hheadD⟩
      · exact Prod.ext hqbase rfl

/-- The planar boundary of the zero extension is precisely the local set of representatives of
the quotient boundary. -/
theorem matchingCylinderLocalFillingLift_boundarySet_eq
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (τ : MatchingCylinderCube P → Bool) (S : Finset (MatchingCylinderPlaquette P))
    (hS : ∀ p, p ∈ S ↔ p ∈ matchingCylinderBoundary P τ)
    (hbuffer : ∀ x ∈ D, τ (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D) :
    planarFillingBoundary (matchingCylinderLocalFillingLift P D τ) =
      (matchingCylinderLocalBoundaryBondSet P D S : Set Bond) := by
  ext b
  constructor
  · intro hb
    have hexact := matchingCylinderLocalFillingLift_boundary_exact P D τ hbuffer b
    rcases hexact.mp hb with ⟨hloc, hq⟩
    change b ∈ (matchingCylinderLocalBondSet D).filter
      (fun q => matchingCylinderPlaquetteMk P q ∈ S)
    rw [Finset.mem_filter]
    exact ⟨hloc, (hS (matchingCylinderPlaquetteMk P b)).2 hq⟩
  · intro hb
    change b ∈ (matchingCylinderLocalBondSet D).filter
      (fun q => matchingCylinderPlaquetteMk P q ∈ S) at hb
    rw [Finset.mem_filter] at hb
    have hq : matchingCylinderPlaquetteMk P b ∈ matchingCylinderBoundary P τ :=
      (hS (matchingCylinderPlaquetteMk P b)).1 hb.2
    exact (matchingCylinderLocalFillingLift_boundary_exact P D τ hbuffer b).mpr ⟨hb.1, hq⟩

/-- Plaquettes in an injective local window have at most one planar bond lift. -/
theorem matchingCylinderPlaquetteMk_injectiveOn_localBondSet
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (hinj : ∀ x ∈ D, ∀ y ∈ D,
      (QuotientAddGroup.mk x : MatchingCylinderCube P) = QuotientAddGroup.mk y → x = y) :
    Set.InjOn (matchingCylinderPlaquetteMk P) (matchingCylinderLocalBondSet D : Set Bond) := by
  intro b hb b' hb' hproj
  have hbD := (Finset.mem_filter.mp hb).1
  have hb'D := (Finset.mem_filter.mp hb').1
  have hbbase := (Finset.mem_product.mp hbD).1
  have hb'base := (Finset.mem_product.mp hb'D).1
  change (QuotientAddGroup.mk b.1, b.2) =
    (QuotientAddGroup.mk b'.1, b'.2) at hproj
  have hclass : (QuotientAddGroup.mk b.1 : MatchingCylinderCube P) =
      QuotientAddGroup.mk b'.1 :=
    congrArg (fun q : MatchingCylinderPlaquette P => q.1) hproj
  have horient : b.2 = b'.2 :=
    congrArg (fun q : MatchingCylinderPlaquette P => q.2) hproj
  have hbase : b.1 = b'.1 := hinj b.1 hbbase b'.1 hb'base hclass
  exact Prod.ext hbase horient

/-- A quotient plaquette family whose members all have representatives in the retained window
is exactly the image of its local planar bond representatives. -/
theorem matchingCylinderLocalBoundaryBondSet_image
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (S : Finset (MatchingCylinderPlaquette P))
    (hcover : ∀ p ∈ S, ∃ b ∈ matchingCylinderLocalBondSet D,
      matchingCylinderPlaquetteMk P b = p) :
    (matchingCylinderLocalBoundaryBondSet P D S).image (matchingCylinderPlaquetteMk P) = S := by
  ext p
  constructor
  · intro hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hb).2
  · intro hp
    obtain ⟨b, hb, hbp⟩ := hcover p hp
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbp ▸ hp⟩, hbp⟩

/-- The retained planar boundary bonds and quotient boundary plaquettes are equivalent
carriers. The equivalence uses the local representative map, and its inverse is unique by
injectivity of the quotient map on the retained cube set (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
noncomputable def matchingCylinderLocalBoundaryRepresentativeEquiv
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (S : Finset (MatchingCylinderPlaquette P))
    (hinj : ∀ x ∈ D, ∀ y ∈ D,
      (QuotientAddGroup.mk x : MatchingCylinderCube P) = QuotientAddGroup.mk y → x = y)
    (hcover : ∀ p ∈ S, ∃ b ∈ matchingCylinderLocalBondSet D,
      matchingCylinderPlaquetteMk P b = p) :
    {b : Bond // b ∈ matchingCylinderLocalBoundaryBondSet P D S} ≃
      {p : MatchingCylinderPlaquette P // p ∈ S} := by
  let f : {b : Bond // b ∈ matchingCylinderLocalBoundaryBondSet P D S} →
      {p : MatchingCylinderPlaquette P // p ∈ S} := fun b =>
        ⟨matchingCylinderPlaquetteMk P b.1, (Finset.mem_filter.mp b.2).2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro b b' h
    apply Subtype.ext
    apply matchingCylinderPlaquetteMk_injectiveOn_localBondSet P D hinj
    · exact (Finset.mem_filter.mp b.2).1
    · exact (Finset.mem_filter.mp b'.2).1
    · exact congrArg Subtype.val h
  · intro p
    obtain ⟨b, hbD, hbp⟩ := hcover p.1 p.2
    refine ⟨⟨b, Finset.mem_filter.mpr ⟨hbD, ?_⟩⟩, ?_⟩
    · rw [hbp]
      exact p.2
    · apply Subtype.ext
      exact hbp

/-- The representative equivalence acts by projection to the same quotient plaquette. -/
theorem matchingCylinderLocalBoundaryRepresentativeEquiv_apply
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (S : Finset (MatchingCylinderPlaquette P))
    (hinj : ∀ x ∈ D, ∀ y ∈ D,
      (QuotientAddGroup.mk x : MatchingCylinderCube P) = QuotientAddGroup.mk y → x = y)
    (hcover : ∀ p ∈ S, ∃ b ∈ matchingCylinderLocalBondSet D,
      matchingCylinderPlaquetteMk P b = p)
    (b : {b : Bond // b ∈ matchingCylinderLocalBoundaryBondSet P D S}) :
    (matchingCylinderLocalBoundaryRepresentativeEquiv P D S hinj hcover b).1 =
      matchingCylinderPlaquetteMk P b.1 := rfl

/-- In an injective periodic window the local representative correspondence preserves the
plaquette mass exactly. -/
theorem matchingCylinderLocalBoundaryBondSet_card_eq
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L) (D : Finset Cube)
    (S : Finset (MatchingCylinderPlaquette P))
    (hinj : ∀ x ∈ D, ∀ y ∈ D,
      (QuotientAddGroup.mk x : MatchingCylinderCube P) = QuotientAddGroup.mk y → x = y)
    (hcover : ∀ p ∈ S, ∃ b ∈ matchingCylinderLocalBondSet D,
      matchingCylinderPlaquetteMk P b = p) :
    (matchingCylinderLocalBoundaryBondSet P D S).card = S.card := by
  have hinj' : Set.InjOn (matchingCylinderPlaquetteMk P)
      (matchingCylinderLocalBoundaryBondSet P D S : Set Bond) := by
    intro b hb b' hb' he
    have hbLocal : b ∈ matchingCylinderLocalBondSet D := by
      change b ∈ matchingCylinderLocalBoundaryBondSet P D S at hb
      simp only [matchingCylinderLocalBoundaryBondSet, Finset.mem_filter] at hb
      exact hb.1
    have hb'Local : b' ∈ matchingCylinderLocalBondSet D := by
      change b' ∈ matchingCylinderLocalBoundaryBondSet P D S at hb'
      simp only [matchingCylinderLocalBoundaryBondSet, Finset.mem_filter] at hb'
      exact hb'.1
    exact matchingCylinderPlaquetteMk_injectiveOn_localBondSet P D hinj hbLocal hb'Local he
  have hcard := Finset.card_image_of_injOn hinj'
  rw [matchingCylinderLocalBoundaryBondSet_image P D S hcover] at hcard
  exact hcard.symm

/-- Local injectivity preserves the contour mass under the lift. -/
theorem matchingCylinderLocalFillingLift_mass_eq
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (τ : MatchingCylinderCube P → Bool)
    (S : Finset (MatchingCylinderPlaquette P))
    (hS : ∀ p, p ∈ S ↔ p ∈ matchingCylinderBoundary P τ)
    (hinj : ∀ x ∈ D, ∀ y ∈ D,
      (QuotientAddGroup.mk x : MatchingCylinderCube P) = QuotientAddGroup.mk y → x = y)
    (hbuffer : ∀ x ∈ D, τ (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, τ q = true → ∃ x ∈ D, QuotientAddGroup.mk x = q) :
    (planarFillingBoundary (matchingCylinderLocalFillingLift P D τ)).ncard = S.card := by
  have hcover := matchingCylinderBoundary_localCover P D τ hbuffer hfillcover
  have hcoverS : ∀ p ∈ S, ∃ b ∈ matchingCylinderLocalBondSet D,
      matchingCylinderPlaquetteMk P b = p := fun p hp => hcover p ((hS p).mp hp)
  have hcard := matchingCylinderLocalBoundaryBondSet_card_eq P D S hinj hcoverS
  rw [matchingCylinderLocalFillingLift_boundarySet_eq P D τ S hS hbuffer,
    Set.ncard_coe_finset]
  exact hcard

/-- The Boltzmann activity is unchanged by the same local lift. -/
theorem matchingCylinderLocalFillingLift_activity_eq
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (τ : MatchingCylinderCube P → Bool)
    (S : Finset (MatchingCylinderPlaquette P)) (β : ℝ)
    (hS : ∀ p, p ∈ S ↔ p ∈ matchingCylinderBoundary P τ)
    (hinj : ∀ x ∈ D, ∀ y ∈ D,
      (QuotientAddGroup.mk x : MatchingCylinderCube P) = QuotientAddGroup.mk y → x = y)
    (hbuffer : ∀ x ∈ D, τ (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧ x - TiltedIsing.unitVec i ∈ D)
    (hfillcover : ∀ q, τ q = true → ∃ x ∈ D, QuotientAddGroup.mk x = q) :
    Real.exp (-β * ((planarFillingBoundary (matchingCylinderLocalFillingLift P D τ)).ncard : ℝ)) =
      Real.exp (-β * (S.card : ℝ)) := by
  rw [matchingCylinderLocalFillingLift_mass_eq P D τ S hS hinj hbuffer hfillcover]

/-- Uniqueness of the zero extension among fillings supported in the retained
set and agreeing with the quotient filling there. -/
theorem matchingCylinderLocalFillingLift_unique
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (τ : MatchingCylinderCube P → Bool) (F : Cube → Bool)
    (hFsupport : {x | F x = true} ⊆ D)
    (hFagree : ∀ x ∈ D, F x = τ (QuotientAddGroup.mk x)) :
    F = matchingCylinderLocalFillingLift P D τ := by
  funext x
  by_cases hx : x ∈ D
  · rw [matchingCylinderLocalFillingLift, if_pos hx]
    exact hFagree x hx
  · have hfalse : F x = false := by
      cases hFx : F x with
      | false => rfl
      | true => exact (False.elim (hx (hFsupport (by simp [hFx]))))
    rw [matchingCylinderLocalFillingLift, if_neg hx, hfalse]

@[expose] noncomputable def matchingCylinderLocalRepresentative
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (q : MatchingCylinderCube P)
    (hq : q ∈ (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) ''
      (D : Set Cube)) : Cube :=
  Classical.choose ((Set.mem_image _ (D : Set Cube) q).mp hq)

theorem matchingCylinderLocalRepresentative_spec
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube) (q : MatchingCylinderCube P) (hq : q ∈
      (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) '' (D : Set Cube)) :
    matchingCylinderLocalRepresentative P D q hq ∈ D ∧
      (QuotientAddGroup.mk (matchingCylinderLocalRepresentative P D q hq) :
        MatchingCylinderCube P) = q :=
  Classical.choose_spec ((Set.mem_image _ (D : Set Cube) q).mp hq)

/-- The quotient map identifies binary fillings supported on the retained local image with
planar binary fillings supported in the chosen section. The forward map is zero extension; the
inverse uses the unique retained representative. This is the filling-level equivalence underlying
the contour carrier comparison (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
noncomputable def matchingCylinderLocalFillingLiftEquiv
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (D : Finset Cube)
    (hinj : Set.InjOn
      (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) (D : Set Cube)) :
    {τ : MatchingCylinderCube P → Bool //
        {q | τ q = true} ⊆
          (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) '' (D : Set Cube)} ≃
      {F : Cube → Bool // {x | F x = true} ⊆ (D : Set Cube)} where
  toFun τ :=
    ⟨matchingCylinderLocalFillingLift P D τ.1,
      matchingCylinderLocalFillingLift_support_subset P D τ.1⟩
  invFun F := by
    classical
    refine ⟨fun q => if hq : q ∈
        (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) '' (D : Set Cube)
      then F.1 (matchingCylinderLocalRepresentative P D q hq) else false, ?_⟩
    intro q hq
    change (if hi : q ∈
        (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) '' (D : Set Cube)
      then F.1 (matchingCylinderLocalRepresentative P D q hi) else false) = true at hq
    by_cases hi : q ∈
        (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) '' (D : Set Cube)
    · exact hi
    · simp [hi] at hq
  left_inv τ := by
    classical
    apply Subtype.ext
    funext q
    by_cases hq : q ∈
        (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) '' (D : Set Cube)
    · obtain ⟨hqD, hqproj⟩ := matchingCylinderLocalRepresentative_spec P D q hq
      change (if h : q ∈
          (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) '' (D : Set Cube)
        then matchingCylinderLocalFillingLift P D τ.1
          (matchingCylinderLocalRepresentative P D q h)
        else false) = τ.1 q
      rw [dif_pos hq, matchingCylinderLocalFillingLift, if_pos hqD, hqproj]
    · have hzero : τ.1 q = false := by
        cases hval : τ.1 q with
        | false => rfl
        | true => exact False.elim (hq (τ.2 (by simpa [hval])))
      change (if h : q ∈
          (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinderCube P)) '' (D : Set Cube)
        then matchingCylinderLocalFillingLift P D τ.1
          (matchingCylinderLocalRepresentative P D q h)
        else false) = τ.1 q
      rw [dif_neg hq, hzero]
  right_inv F := by
    classical
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ D
    · have hq : (QuotientAddGroup.mk x : MatchingCylinderCube P) ∈
          (fun y : Cube => (QuotientAddGroup.mk y : MatchingCylinderCube P)) '' (D : Set Cube) :=
        ⟨x, hx, rfl⟩
      obtain ⟨hqD, hqproj⟩ :=
        matchingCylinderLocalRepresentative_spec P D (QuotientAddGroup.mk x) hq
      have hsame : matchingCylinderLocalRepresentative P D (QuotientAddGroup.mk x) hq = x :=
        hinj hqD hx hqproj
      change (if h : x ∈ D then
          (if hq' : (QuotientAddGroup.mk x : MatchingCylinderCube P) ∈
              (fun y : Cube => (QuotientAddGroup.mk y : MatchingCylinderCube P)) '' (D : Set Cube)
            then F.1 (matchingCylinderLocalRepresentative P D (QuotientAddGroup.mk x) hq')
            else false) else false) = F.1 x
      rw [dif_pos hx, dif_pos hq, hsame]
    · have hfalse : F.1 x = false := by
        cases hval : F.1 x with
        | false => rfl
        | true => exact False.elim (hx (F.2 (by simpa [hval])))
      change (if h : x ∈ D then
          (if hq' : (QuotientAddGroup.mk x : MatchingCylinderCube P) ∈
              (fun y : Cube => (QuotientAddGroup.mk y : MatchingCylinderCube P)) '' (D : Set Cube)
            then F.1 (matchingCylinderLocalRepresentative P D (QuotientAddGroup.mk x) hq')
            else false) else false) = F.1 x
      simp [hx, hfalse]

/-- Reindex a restricted hard-core gas along an equivalence of its contour types. The
compatibility and activity identities are precisely the data needed to transport the gas law. -/
noncomputable def gasAllowedFamilyEquiv
    {G H : ContourGasCarrier} (e : G.Carrier ≃ H.Carrier)
    {L : Set G.Carrier} {M : Set H.Carrier}
    (hallowed : ∀ x, x ∈ L ↔ e x ∈ M)
    (hcompatible : ∀ x y, Compatible G x y ↔ Compatible H (e x) (e y)) :
    GasAllowedFamily (G := G) L ≃ GasAllowedFamily (G := H) M where
  toFun F := by
    refine ⟨⟨(Equiv.finsetCongr e) F.val.val, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      have hx' : e.symm x ∈ F.val.val := by simpa using hx
      have hy' : e.symm y ∈ F.val.val := by simpa using hy
      have hxy' : e.symm x ≠ e.symm y := by
        intro h
        apply hxy
        simpa using congrArg e h
      simpa using (hcompatible (e.symm x) (e.symm y)).mp
        (F.val.property hx' hy' hxy')
    · intro y hy
      have hy' : e.symm y ∈ F.val.val := by simpa using hy
      simpa using (hallowed (e.symm y)).mp (F.property hy')
  invFun F := by
    refine ⟨⟨(Equiv.finsetCongr e.symm) F.val.val, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      have hx' : e x ∈ F.val.val := by simpa using hx
      have hy' : e y ∈ F.val.val := by simpa using hy
      have hxy' : e x ≠ e y := by
        intro h
        apply hxy
        exact e.injective h
      exact (hcompatible x y).mpr (F.val.property hx' hy' hxy')
    · intro x hx
      have hx' : e x ∈ F.val.val := by simpa using hx
      exact (hallowed x).mpr (F.property hx')
  left_inv F := by
    apply Subtype.ext
    apply Subtype.ext
    apply Finset.ext
    intro x
    simp
  right_inv F := by
    apply Subtype.ext
    apply Subtype.ext
    apply Finset.ext
    intro x
    simp

/-- A type equivalence preserving allowedness, compatibility and activity preserves the
partition function of the restricted hard-core gas. -/
theorem contourGas_partition_eq_of_equiv
    {G H : ContourGasCarrier} (e : G.Carrier ≃ H.Carrier)
    {L : Set G.Carrier} {M : Set H.Carrier}
    (hallowed : ∀ x, x ∈ L ↔ e x ∈ M)
    (hcompatible : ∀ x y, Compatible G x y ↔ Compatible H (e x) (e y))
    (z : G.Carrier → NNReal) (w : H.Carrier → NNReal)
    (hactivity : ∀ x, z x = w (e x)) :
    ContourGas.partition (G := G) z L = ContourGas.partition (G := H) w M := by
  let E := gasAllowedFamilyEquiv e hallowed hcompatible
  have hweight (F : GasAllowedFamily (G := G) L) :
      familyWeight G z F.val = familyWeight H w (E F).val := by
    simp [familyWeight, E, gasAllowedFamilyEquiv, Equiv.finsetCongr_apply,
      Finset.prod_map, hactivity]
  unfold ContourGas.partition
  rw [← E.tsum_eq (fun F => familyWeight H w F.val)]
  apply tsum_congr
  intro F
  exact hweight F

/-- The existence of a finite-normalizer law is transported by the same contour equivalence. -/
theorem contourGas_law_transport_of_equiv
    {G H : ContourGasCarrier} (e : G.Carrier ≃ H.Carrier)
    {L : Set G.Carrier} {M : Set H.Carrier}
    (hallowed : ∀ x, x ∈ L ↔ e x ∈ M)
    (hcompatible : ∀ x y, Compatible G x y ↔ Compatible H (e x) (e y))
    (z : G.Carrier → NNReal) (w : H.Carrier → NNReal)
    (hactivity : ∀ x, z x = w (e x))
    (π : ContourGas.Law (G := G) z L) :
    ContourGas.Law (G := H) w M := by
  refine ⟨?_⟩
  rw [← contourGas_partition_eq_of_equiv e hallowed hcompatible z w hactivity]
  exact π.partition_ne_top

end TiltedIsing.Impl.Ising
end

