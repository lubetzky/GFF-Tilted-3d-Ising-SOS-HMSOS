-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityMetric
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicProximity

/-! # Exact covered-triangle balls for the SOS restricted kernel
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. Containment refers to the whole
closed triangle region. No fundamental-domain cut or graph-metric substitution
is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge Metric
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance ballGeometryVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance ballGeometryVertexFintype (n Θ₁ Θ₂ : ℕ+) : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

/-- The triangles entirely contained in the source flat quotient ball. -/
def sosTriangleBall (n Θ₁ Θ₂ : ℕ+) (o : FlatDiagonalTorus n Θ₁ Θ₂) (r : ℝ) :
    Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  Finset.univ.filter fun x => quotientTriangleRegion n Θ₁ Θ₂ x ⊆ flatTorusBall n Θ₁ Θ₂ o r

/-- A connected union reaching from the observation half-ball out of the
kernel ball has the source flat diameter at least r/2. -/
theorem sosLocality_ballCrossing_diameter {n Θ₁ Θ₂ : ℕ+}
    (U A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (o : FlatDiagonalTorus n Θ₁ Θ₂) (r : ℝ)
    (hA : A ⊆ sosTriangleBall n Θ₁ Θ₂ o (r/2))
    {x y : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (hxA : x ∈ A) (hx : x ∈ U) (hy : y ∈ U)
    (hyB : y ∉ sosTriangleBall n Θ₁ Θ₂ o r) :
    r/2 ≤ periodicCoveredDiameter n Θ₁ Θ₂ U := by
  have hxB := (Finset.mem_filter.mp (hA hxA)).2
  have hbad : ¬ quotientTriangleRegion n Θ₁ Θ₂ y ⊆ flatTorusBall n Θ₁ Θ₂ o r := by
    intro h
    exact hyB (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨w,hw,hwB⟩ := Set.not_subset.mp hbad
  obtain ⟨z,hz⟩ := (isConnected_quotientTriangleRegion n Θ₁ Θ₂ x).nonempty
  have hzB := hxB hz
  rw [flatTorusBall_eq_dist] at hwB hzB
  change flatTorusDist n Θ₁ Θ₂ z o < r/2 at hzB
  have hwge : r ≤ flatTorusDist n Θ₁ Θ₂ w o := le_of_not_gt hwB
  have htri := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ w)
    (orthonormalTorusEquiv n Θ₁ Θ₂ z) (orthonormalTorusEquiv n Θ₁ Θ₂ o)
  change flatTorusDist n Θ₁ Θ₂ w o ≤ flatTorusDist n Θ₁ Θ₂ w z +
    flatTorusDist n Θ₁ Θ₂ z o at htri
  have hbd := ((isCompact_periodicCoveredSupportRegion n Θ₁ Θ₂ U).image
    (continuous_orthonormalTorusEquiv n Θ₁ Θ₂)).isBounded
  have hzw : flatTorusDist n Θ₁ Θ₂ w z ≤ periodicCoveredDiameter n Θ₁ Θ₂ U := by
    apply dist_le_diam_of_mem hbd
    · refine ⟨w,?_,rfl⟩
      rw [periodicCoveredSupportRegion_eq_biUnion]
      exact Set.mem_iUnion₂.mpr ⟨y,hy,hw⟩
    · refine ⟨z,?_,rfl⟩
      rw [periodicCoveredSupportRegion_eq_biUnion]
      exact Set.mem_iUnion₂.mpr ⟨x,hx,hz⟩
  linarith

/-- Source separation of the complete covered triangle regions. -/
def SosTriangleSetsSeparated {n Θ₁ Θ₂ : ℕ+}
    (A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A', ∀ p ∈ quotientTriangleRegion n Θ₁ Θ₂ x,
    ∀ q ∈ quotientTriangleRegion n Θ₁ Θ₂ y, r ≤ flatTorusDist n Θ₁ Θ₂ p q

/-- A union meeting separated observation sets has the same flat
separation as a lower bound on its covered diameter. -/
theorem sosLocality_separatedUnion_diameter {n Θ₁ Θ₂ : ℕ+}
    (U A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ)
    (hsep : SosTriangleSetsSeparated A A' r)
    {x y : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (hxA : x ∈ A) (hx : x ∈ U) (hyA : y ∈ A') (hy : y ∈ U) :
    r ≤ periodicCoveredDiameter n Θ₁ Θ₂ U := by
  obtain ⟨p,hp⟩ := (isConnected_quotientTriangleRegion n Θ₁ Θ₂ x).nonempty
  obtain ⟨q,hq⟩ := (isConnected_quotientTriangleRegion n Θ₁ Θ₂ y).nonempty
  apply (hsep x hxA y hyA p hp q hq).trans
  apply dist_le_diam_of_mem
    (((isCompact_periodicCoveredSupportRegion n Θ₁ Θ₂ U).image
      (continuous_orthonormalTorusEquiv n Θ₁ Θ₂)).isBounded)
  · refine ⟨p,?_,rfl⟩
    rw [periodicCoveredSupportRegion_eq_biUnion]
    exact Set.mem_iUnion₂.mpr ⟨x,hx,hp⟩
  · refine ⟨q,?_,rfl⟩
    rw [periodicCoveredSupportRegion_eq_biUnion]
    exact Set.mem_iUnion₂.mpr ⟨y,hy,hq⟩

end
end TiltedIsing.Impl.Sos
end
