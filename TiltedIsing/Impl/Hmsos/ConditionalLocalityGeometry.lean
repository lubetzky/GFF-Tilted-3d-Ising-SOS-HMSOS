-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityKernel
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintPaths

/-! # Geometry of radius-truncated HMSOS states

Source: §6.3.1 [`sec:hmsos-reconstruction`]. A supported transverse site is
anchored by the reference dot in its sorting column. The radius-two footprint
contains the dots over a support and its quotient star-neighborhood. -/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos
open scoped Classical

noncomputable local instance conditionalGeometrySiteDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
noncomputable local instance conditionalGeometryTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
noncomputable local instance conditionalGeometryQuotientSiteDecidableEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _

/-- Reference balls are increasing with their integer radii. -/
theorem hmsosReferenceBall_mono {n Θ₁ Θ₂ : ℕ+}
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) {r s : ℕ}
    (hrs : r ≤ s) : hmsosReferenceBall o r ⊆ hmsosReferenceBall o s := by
  intro v hv
  change (honeycombTorus n Θ₁ Θ₂).edist v o < (r : ℕ∞) at hv
  change (honeycombTorus n Θ₁ Θ₂).edist v o < (s : ℕ∞)
  exact hv.trans_le (by exact_mod_cast hrs)

/-- The reference triangle at the lower endpoint of the dot over a transverse site.
The chosen representative is only a coordinate convenience; the projected triangle is in the
reference quotient (§6.3.1 [`sec:hmsos-reconstruction`]). -/
@[expose] noncomputable def hmsosReferenceSiteVertex {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : TransverseTorus n Θ₁ Θ₂) :
    QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) :=
  (projectPeriodicTile n Θ₁ Θ₂
    (surfacePlaquetteEdge φ.spin (φ.dot (footprintSquareLift v)))).1

/-- The reference triangle anchoring a quotient site depends only on the sorting height in its
column. This is the coordinate form of agreement of the reference tilings on a local ball
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosReferenceSiteVertex_eq_of_height_eq {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (v : TransverseTorus n Θ₁ Θ₂)
    (hh : ψ.height (footprintSquareLift v) = φ.height (footprintSquareLift v)) :
    hmsosReferenceSiteVertex ψ v = hmsosReferenceSiteVertex φ v := by
  let x := footprintSquareLift v
  have hedge : surfacePlaquetteEdge ψ.spin (ψ.dot x) =
      surfacePlaquetteEdge φ.spin (φ.dot x) := by
    simp only [surfacePlaquetteEdge, PeriodicFootprintReference.dot]
    rw [hh]
  change (projectPeriodicTile n Θ₁ Θ₂
    (surfacePlaquetteEdge ψ.spin (ψ.dot (footprintSquareLift v)))).1 = _
  rw [hedge]
  rfl

/-- Any site in the radius-two footprint neighborhood has its reference dot in the footprint. -/
theorem hmsosReferenceSiteVertex_mem_ball_of_footprintNeighborhood {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hfoot : hmsosFootprintContainedInBall φ D o r)
    {v : TransverseTorus n Θ₁ Θ₂}
    (hv : v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D) :
    hmsosReferenceSiteVertex φ v ∈ hmsosReferenceBall o r := by
  let x := footprintSquareLift v
  have hx : QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
    simpa [x, footprintSquareLift_mk]
  have hdot := footprintDot_mem φ D x hx
  let t := projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x))
  have ht : t ∈ periodicFootprintPattern φ D := by
    have ht' : t ∈ periodicFootprintTiles φ D := ⟨φ.dot x, hdot, rfl⟩
    simpa only [← periodicFootprintPattern_coe, Finset.mem_coe] using ht'
  have hend := hfoot t ht
  exact hend.1

/-- Quotient sites at graph distance at most one from a support. -/
def hmsosQuotientSupportStarNeighborhood (Q : FiniteTransverseQuotient)
    (D : Set (TransverseQuotientSites Q)) : Set (TransverseQuotientSites Q) :=
  {v | ∃ u ∈ D, quotientSqStarAdj Q u v}

theorem hmsosQuotientSupportStarNeighborhood_mem_of_mem (Q : FiniteTransverseQuotient)
    (D : Set (TransverseQuotientSites Q)) {v : TransverseQuotientSites Q}
    (hv : v ∈ D) : v ∈ hmsosQuotientSupportStarNeighborhood Q D :=
  ⟨v, hv, Or.inl rfl⟩

/-- Every lift in the unit neighborhood of a quotient support projects to that support's
quotient star-neighborhood. -/
theorem hmsos_quotientSupportLift_nbhd1_site_mem_star (Q : FiniteTransverseQuotient)
    (D : Set (TransverseQuotientSites Q)) (x : Square)
    (hx : x ∈ nbhd1 (quotientSupportLift Q D)) :
    QuotientAddGroup.mk x ∈ hmsosQuotientSupportStarNeighborhood Q D := by
  classical
  change sqStarDistToSet x (quotientSupportLift Q D) ≤ 1 at hx
  by_cases hnonempty : (quotientSupportLift Q D).Nonempty
  · obtain ⟨y, hy, hInf⟩ := csInf_mem
      (hnonempty.image fun y => (sqStarDist x y : WithTop ℕ))
    change sInf ((fun y => (sqStarDist x y : WithTop ℕ)) ''
      quotientSupportLift Q D) ≤ 1 at hx
    rw [← hInf] at hx
    change (sqStarDist x y : WithTop ℕ) ≤ 1 at hx
    have hdist : sqStarDist x y ≤ 1 := WithTop.coe_le_coe.mp hx
    have hyD : QuotientAddGroup.mk y ∈ D := by
      simpa [quotientSupportLift] using hy
    by_cases hxy : y = x
    · subst y
      exact ⟨x, hyD, Or.inl rfl⟩
    · have hmax : max (Int.natAbs (x.1 - y.1))
          (Int.natAbs (x.2 - y.2)) = 1 := by
        rw [sqStarDist_eq_supDist] at hdist
        have hpos : 0 < max (Int.natAbs (x.1 - y.1))
            (Int.natAbs (x.2 - y.2)) := by
          by_contra hn
          have hzero : x.1 - y.1 = 0 ∧ x.2 - y.2 = 0 := by
            have hzero' : max (Int.natAbs (x.1 - y.1))
                (Int.natAbs (x.2 - y.2)) = 0 := by omega
            have h1 : Int.natAbs (x.1 - y.1) = 0 := by omega
            have h2 : Int.natAbs (x.2 - y.2) = 0 := by omega
            exact ⟨Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2⟩
          have : y = x := by ext <;> omega
          exact hxy this
        omega
      have hstar : SqStarAdj y x := by
        refine ⟨hxy, ?_⟩
        have hcoord₁ : y.1 - x.1 = -(x.1 - y.1) := by omega
        have hcoord₂ : y.2 - x.2 = -(x.2 - y.2) := by omega
        calc
          max (Int.natAbs (y.1 - x.1)) (Int.natAbs (y.2 - x.2)) =
              max (Int.natAbs (-(x.1 - y.1)))
                (Int.natAbs (-(x.2 - y.2))) := by rw [hcoord₁, hcoord₂]
          _ = max (Int.natAbs (x.1 - y.1)) (Int.natAbs (x.2 - y.2)) := by
            rw [Int.natAbs_neg, Int.natAbs_neg]
          _ = 1 := hmax
      exact ⟨y, hyD, Or.inr ⟨y, x, rfl, rfl, hstar⟩⟩
  · have hEmpty : quotientSupportLift Q D = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hnonempty
    simp [sqStarDistToSet, hEmpty] at hx

/-- A quotient star-neighborhood is contained in the source radius-two footprint neighborhood.
This uses the square-coordinate realization of quotient star-adjacency and remains valid when
periods identify different offsets. -/
theorem hmsosSupportStar_subset_footprintNeighborhood {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    hmsosQuotientSupportStarNeighborhood (periodicFootprintQuotient n Θ₁ Θ₂)
        (D : Set (TransverseTorus n Θ₁ Θ₂)) ⊆
      (periodicFootprintNeighborhood n Θ₁ Θ₂ D : Set (TransverseTorus n Θ₁ Θ₂)) := by
  classical
  intro v hv
  rcases hv with ⟨u, hu, hadj⟩
  let uT : TransverseTorus n Θ₁ Θ₂ := u
  rcases hadj with huv | ⟨a, b, ha, hb, hstar⟩
  · subst v
    exact Finset.mem_biUnion.mpr ⟨uT, hu,
      Finset.mem_image.mpr ⟨(0, 0), by simp [footprintOffsets], by
        change uT + (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)
          (0 : HexCoord) : TransverseTorus n Θ₁ Θ₂) = uT
        rw [QuotientAddGroup.mk_zero, add_zero]⟩⟩
  · have h1 : Int.natAbs (a.1 - b.1) ≤ 1 := by
      have h := le_max_left (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2))
      rw [hstar.2] at h
      omega
    have h2 : Int.natAbs (a.2 - b.2) ≤ 1 := by
      have h := le_max_right (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2))
      rw [hstar.2] at h
      omega
    have hoff : b - a ∈ footprintOffsets := by
      simp only [footprintOffsets, Finset.mem_Icc, Prod.le_def, Prod.sub_def]
      constructor <;> constructor <;> omega
    let aT : TransverseTorus n Θ₁ Θ₂ := a
    let bT : TransverseTorus n Θ₁ Θ₂ := b
    let vT : TransverseTorus n Θ₁ Θ₂ := v
    have haT : (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) a :
        TransverseTorus n Θ₁ Θ₂) = uT := by
      change QuotientAddGroup.mk a = u
      exact ha
    have hbT : (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) b :
        TransverseTorus n Θ₁ Θ₂) = vT := by
      change QuotientAddGroup.mk b = v
      exact hb
    apply Finset.mem_biUnion.mpr
    refine ⟨uT, hu, Finset.mem_image.mpr ⟨b - a, hoff, ?_⟩⟩
    have hsum : uT + (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)
        (b - a) : TransverseTorus n Θ₁ Θ₂) = vT := by
      calc
        _ = (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) a :
            TransverseTorus n Θ₁ Θ₂) +
            (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)
              (b - a) : TransverseTorus n Θ₁ Θ₂) := congrArg
                (fun z : TransverseTorus n Θ₁ Θ₂ => z +
                  (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)
                    (b - a) : TransverseTorus n Θ₁ Θ₂)) haT.symm
        _ = QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) b := by
          rw [← QuotientAddGroup.mk_add]
          congr 1
          ext <;> simp
        _ = vT := hbT
    exact hsum

/-- The footprint-truncation condition places the reference dots over every supported site and
its star-neighbors in the same ball. Thus the geometric margin can be zero for this carrier;
the source's allowed absolute enlargement also follows. -/
theorem hmsosReferenceSiteVertex_mem_ball_of_star {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hfoot : hmsosFootprintContainedInBall φ D o r)
    {v : TransverseTorus n Θ₁ Θ₂}
    (hv : v ∈ hmsosQuotientSupportStarNeighborhood (periodicFootprintQuotient n Θ₁ Θ₂)
      (D : Set (TransverseTorus n Θ₁ Θ₂))) :
    hmsosReferenceSiteVertex φ v ∈ hmsosReferenceBall o r := by
  exact hmsosReferenceSiteVertex_mem_ball_of_footprintNeighborhood φ D o r hfoot
    (hmsosSupportStar_subset_footprintNeighborhood D hv)

/-- Reference data on the enlarged ball determines the height comparison on the local footprint
neighborhood. The height comparison is expressed in a common lift, as in the source's local
reference argument (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosLocalHeight_eq_on_footprintNeighborhood {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (K : ℤ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hfoot : hmsosFootprintContainedInBall φ D o r)
    (hlocal : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o r →
        ψ.height (x + (K, K)) = φ.height x + K) :
    ∀ x : HexCoord,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
        ψ.height (x + (K, K)) = φ.height x + K := by
  intro x hx
  apply hlocal x
  exact hmsosReferenceSiteVertex_mem_ball_of_footprintNeighborhood φ D o r hfoot hx

/-- A defect whose complete footprint lies in the radius ball has its entire quotient fiber
replacement neighborhood there
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosLocalHeight_eq_on_quotientFiberNeighborhood {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (K : ℤ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hfoot : hmsosFootprintContainedInBall φ D o r)
    (hlocal : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o r →
        ψ.height (x + (K, K)) = φ.height x + K) :
    ∀ x, x ∈ nbhd1 (quotientSupportLift (periodicFootprintQuotient n Θ₁ Θ₂)
        ((show Finset (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)) from D) : Set _)) →
      ψ.height (x + (K, K)) = φ.height x + K := by
  intro x hx
  let DQ : Finset (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)) := D
  have hstar := hmsos_quotientSupportLift_nbhd1_site_mem_star
    (periodicFootprintQuotient n Θ₁ Θ₂)
    (DQ : Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) x hx
  have hfootN := hmsosSupportStar_subset_footprintNeighborhood D hstar
  exact hmsosLocalHeight_eq_on_footprintNeighborhood φ ψ K D o r hfoot hlocal x hfootN

/-- A single common-lift height identity gives the corresponding spin identity in that cube.
This is the pointwise form of the reference spin transport used in the local paste
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
private theorem periodicReference_spin_shift_of_pointwise_height
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (K : ℤ) (c : Cube)
    (hheight : ψ.height (transverseProjection c + (K, K)) =
      φ.height (transverseProjection c) + K) :
    ψ.spin (c + (K, K, K)) = φ.spin c := by
  rcases c with ⟨z, ⟨x, y⟩⟩
  have hh := hheight
  change ψ.height (x + K, y + K) = φ.height (x, y) + K at hh
  change ψ.spin (z + K, x + K, y + K) = φ.spin (z, x, y)
  rw [ψ.graph (x + K, y + K) (z + K), φ.graph (x, y) z]
  rw [hh]
  have hlt : z + K < φ.height (x, y) + K ↔ z < φ.height (x, y) := by omega
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using hlt

/-- Spin transport in the sorting coordinates of the quotient fiber, whose base square is
`squareOfCube c` (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPeriodicReference_spin_shift_of_height {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (K : ℤ) (c : Cube)
    (hheight : ψ.height (squareOfCube c + (K, K)) =
      φ.height (squareOfCube c) + K) :
    ψ.sortSpin (c + (K, K, K)) = φ.sortSpin c := by
  have hsort : footprintSortCube (c + (K, K, K)) =
      footprintSortCube c + (K, K, K) := by
    rcases c with ⟨x, ⟨y, z⟩⟩
    rfl
  have hh : ψ.height (transverseProjection (footprintSortCube c) + (K, K)) =
      φ.height (transverseProjection (footprintSortCube c)) + K := by
    simpa [footprintSortCube, squareOfCube, transverseProjection, Prod.add_def] using hheight
  change ψ.spin (footprintSortCube (c + (K, K, K))) =
    φ.spin (footprintSortCube c)
  rw [hsort]
  exact periodicReference_spin_shift_of_pointwise_height φ ψ K
    (footprintSortCube c) hh

/-- Cubes whose column bases are anchored in a reference ball form the radius mask used by the
paste argument (§6.3.1 [`sec:hmsos-reconstruction`]). -/
def hmsosCubeColumnMask {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (ρ : ℕ) : Set Cube :=
  {c | hmsosReferenceSiteVertex φ
    (QuotientAddGroup.mk (squareOfCube c)) ∈ hmsosReferenceBall o ρ}

private theorem hmsosComponentFinset_mem_iff {Q : FiniteTransverseQuotient}
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent)
    (v : TransverseQuotientSites Q) :
    v ∈ quotientSupportComponentFinset Q U c ↔
      ∃ hv : v ∈ U, (QuotientSupportGraphOn Q U).connectedComponentMk ⟨v, hv⟩ = c := by
  classical
  simp [quotientSupportComponentFinset]

private theorem hmsosComponentFamily_covers {Q : FiniteTransverseQuotient}
    (U : Finset (TransverseQuotientSites Q)) :
    (quotientSupportComponentFamily Q U).biUnion id = U := by
  classical
  ext v
  constructor
  · intro hv
    rcases Finset.mem_biUnion.mp hv with ⟨D, hD, hvD⟩
    rcases Finset.mem_image.mp hD with ⟨c, -, rfl⟩
    exact (hmsosComponentFinset_mem_iff U c v).mp hvD |>.choose
  · intro hv
    let c := (QuotientSupportGraphOn Q U).connectedComponentMk ⟨v, hv⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨quotientSupportComponentFinset Q U c, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    · exact (hmsosComponentFinset_mem_iff U c v).mpr ⟨hv, rfl⟩

/-- Every site of a finite quotient support belongs to one member of its component family. -/
theorem hmsos_mem_componentFamily {Q : FiniteTransverseQuotient}
    (U : Finset (TransverseQuotientSites Q)) {v : TransverseQuotientSites Q}
    (hv : v ∈ U) :
    ∃ D ∈ quotientSupportComponentFamily Q U, v ∈ D := by
  have hv' : v ∈ (quotientSupportComponentFamily Q U).biUnion id := by
    rw [hmsosComponentFamily_covers U]
    exact hv
  rcases Finset.mem_biUnion.mp hv' with ⟨D, hD, hvD⟩
  exact ⟨D, hD, hvD⟩

/-- The radius-two footprint neighborhood of a full support is covered by the same
neighborhoods of its connected components. -/
theorem hmsosFootprintNeighborhood_component_cover {n Θ₁ Θ₂ : ℕ+}
    (U : Finset (TransverseTorus n Θ₁ Θ₂))
    {v : TransverseTorus n Θ₁ Θ₂}
    (hv : v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ U) :
    ∃ D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
        (U : Finset (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))),
      v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
  classical
  rcases Finset.mem_biUnion.mp hv with ⟨u, huU, hvu⟩
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let UQ : Finset (TransverseQuotientSites Q) := U
  let uQ : TransverseQuotientSites Q := u
  have huQ : uQ ∈ UQ := huU
  have hu : uQ ∈ (quotientSupportComponentFamily Q UQ).biUnion id := by
    rw [hmsosComponentFamily_covers UQ]
    exact huQ
  rcases Finset.mem_biUnion.mp hu with ⟨D, hD, huD⟩
  exact ⟨D, hD, Finset.mem_biUnion.mpr ⟨u, huD, hvu⟩⟩

/-- If every connected defect footprint of a truncated state lies in the radius ball, the
common-lift height equality holds on the footprint neighborhood of its full support. -/
theorem hmsosLocalHeight_eq_on_truncatedFiberSupportNeighborhood {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (K : ℤ)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hσ : HmsosRadiusTruncatedState φ o r σ)
    (hlocal : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o r →
        ψ.height (x + (K, K)) = φ.height x + K) :
    ∀ x, QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight σ) → ψ.height (x + (K, K)) = φ.height x + K := by
  intro x hx
  let U := quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight σ
  obtain ⟨D, hD, hxD⟩ := hmsosFootprintNeighborhood_component_cover U hx
  exact hmsosLocalHeight_eq_on_footprintNeighborhood φ ψ K D o r (hσ.2 D hD)
    hlocal x hxD

/-- Every radius-truncated quotient-fiber state agrees with its reference outside the cube-column
mask. The three fiber constraints themselves are periodicity, `PlaneNoBubble`, and the per-column
charge identity in `QuotientOneStepFiber`; this lemma uses the exact disagreement support to
localize the state (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosRadiusTruncatedState_eq_reference_outside_mask {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hσ : HmsosRadiusTruncatedState φ o r σ)
    {c : Cube} (hc : c ∉ hmsosCubeColumnMask φ o r) :
    σ.1 c = sosSpin φ.quotientHeight.val c := by
  classical
  let U := quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight σ
  by_contra hne
  have hdiff : squareOfCube c ∈ PlaneDiffSupport σ.1 φ.quotientHeight.val := by
    change column σ.1 (squareOfCube c) ≠
      column (sosSpin φ.quotientHeight.val) (squareOfCube c)
    intro hcol
    exact hne (congrFun hcol c.2.2)
  have hU : (QuotientAddGroup.mk (squareOfCube c) :
      TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)) ∈
      (U : Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) := by
    have hlift := quotientFiberDefectSupport_lift
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ
    have hdiff' : squareOfCube c ∈ quotientSupportLift
        (periodicFootprintQuotient n Θ₁ Θ₂)
        (U : Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) := by
      rw [← hlift]
      exact hdiff
    simpa [quotientSupportLift] using hdiff'
  have hcomponent : ∃ D ∈ quotientSupportComponentFamily
      (periodicFootprintQuotient n Θ₁ Θ₂) U,
      (QuotientAddGroup.mk (squareOfCube c) :
        TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)) ∈
        (D : Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) := by
    let Q := periodicFootprintQuotient n Θ₁ Θ₂
    let x : TransverseQuotientSites Q := QuotientAddGroup.mk (squareOfCube c)
    let C := QuotientSupportGraphOn Q U
    let component := C.connectedComponentMk ⟨x, hU⟩
    refine ⟨quotientSupportComponentFinset Q U component, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨component, Finset.mem_univ _, rfl⟩
    · exact (hmsosComponentFinset_mem_iff U component x).mpr ⟨hU, rfl⟩
  obtain ⟨D, hD, hcD⟩ := hcomponent
  have hfoot := hσ.2 D hD
  have hball := hmsosReferenceSiteVertex_mem_ball_of_star φ D o r hfoot
    (hmsosQuotientSupportStarNeighborhood_mem_of_mem
      (periodicFootprintQuotient n Θ₁ Θ₂)
      (D : Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) hcD)
  exact hc hball

end TiltedIsing.Impl.Hmsos

end
