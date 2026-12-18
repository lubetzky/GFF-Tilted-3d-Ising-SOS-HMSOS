-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarChart

/-! # Lifting every finite support through one common chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]: supports in an embedded lifted pattern are recovered
simultaneously. All maps below use the existing square lattice and its
actual quotient, and operate on ordinary finite supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance chartSupportSiteDecidableEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _

/-- Lift a quotient support by selecting its sites in one finite chart.
See the proof of Lemma 4.10 [`lem:periodic-locality`]. Outside the chart this is simply restriction to its image. -/
def chartSupportLift (Q : FiniteTransverseQuotient) (U : Finset Square)
    (D : Finset (TransverseQuotientSites Q)) : Finset Square :=
  U.filter fun x => QuotientAddGroup.mk (s := Q.periods) x ∈ D

/-- The support lift remains inside the common chart. -/
theorem chartSupportLift_subset (Q : FiniteTransverseQuotient) (U : Finset Square)
    (D : Finset (TransverseQuotientSites Q)) : chartSupportLift Q U D ⊆ U :=
  Finset.filter_subset _ _

/-- Projection recovers every support contained in the image of the chart. -/
theorem chartSupportLift_image (Q : FiniteTransverseQuotient) (U : Finset Square)
    (D : Finset (TransverseQuotientSites Q))
    (hD : D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) :
    (chartSupportLift Q U D).image (QuotientAddGroup.mk (s := Q.periods)) = D := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hy).2
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hD hx)
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hx⟩, rfl⟩

/-- No choice of a representative remains after projecting a chart support
and lifting it back. -/
theorem chartSupportLift_image_inverse (Q : FiniteTransverseQuotient)
    (U : Finset Square)
    (hU : Set.InjOn (QuotientAddGroup.mk (s := Q.periods)) (U : Set Square))
    (S : Finset Square) (hS : S ⊆ U) :
    chartSupportLift Q U (S.image (QuotientAddGroup.mk (s := Q.periods))) = S := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxU, hx⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
    have he' := hU (hS hy) hxU he
    exact he' ▸ hy
  · intro hx
    exact Finset.mem_filter.mpr ⟨hS hx, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

/-- The same common chart lifts all candidate supports bijectively. -/
def chartSupportEquiv (Q : FiniteTransverseQuotient) (U : Finset Square)
    (hU : Set.InjOn (QuotientAddGroup.mk (s := Q.periods)) (U : Set Square)) :
    {S : Finset Square // S ⊆ U} ≃
      {D : Finset (TransverseQuotientSites Q) //
        D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))} where
  toFun S := ⟨S.val.image (QuotientAddGroup.mk (s := Q.periods)),
    Finset.image_subset_image S.property⟩
  invFun D := ⟨chartSupportLift Q U D.val, chartSupportLift_subset Q U D.val⟩
  left_inv S := Subtype.ext (chartSupportLift_image_inverse Q U hU S.val S.property)
  right_inv D := Subtype.ext (chartSupportLift_image Q U D.val D.property)

/-- Support cardinality is exactly preserved, including the empty support. -/
theorem chartSupportLift_card (Q : FiniteTransverseQuotient) (U : Finset Square)
    (hU : Set.InjOn (QuotientAddGroup.mk (s := Q.periods)) (U : Set Square))
    (D : Finset (TransverseQuotientSites Q))
    (hD : D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) :
    (chartSupportLift Q U D).card = D.card := by
  calc
    _ = ((chartSupportLift Q U D).image
        (QuotientAddGroup.mk (s := Q.periods))).card := by
      symm
      apply Finset.card_image_iff.mpr
      intro x hx y hy he
      exact hU (chartSupportLift_subset Q U D hx) (chartSupportLift_subset Q U D hy) he
    _ = D.card := congrArg Finset.card (chartSupportLift_image Q U D hD)

end
end TiltedIsing.Impl.RG

