-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosWitnessBridges
public import TiltedIsing.Impl.Interface.CarriedFootprintConnected
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicProposition

/-! # Connectivity of the carried SOS triangle support

The source history footprint is connected in the physical face quotient. Each face projects
to one honeycomb edge, and two physically adjacent faces have adjacent projected triangles.
This transfers connectedness to the induced honeycomb graph on the component's lozenge support
(Proposition 3.21 [`prop:sos-witness`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open Set SimpleGraph

noncomputable section

local instance sosWitnessConnectivityTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

@[simp] private theorem sosWitness_adjBB (p q : HexCoord) :
    ¬ honeycomb.Adj (blackVertex p) (blackVertex q) := by
  simp [honeycomb, honeycombForward, blackVertex, whiteVertex]

@[simp] private theorem sosWitness_adjWW (p q : HexCoord) :
    ¬ honeycomb.Adj (whiteVertex p) (whiteVertex q) := by
  simp [honeycomb, honeycombForward, blackVertex, whiteVertex]

@[simp] private theorem sosWitness_adjBW (p q : HexCoord) :
    honeycomb.Adj (blackVertex p) (whiteVertex q) ↔
      q = p - (0, 1) ∨ q = p + (1, 0) ∨ q = p := by
  rw [honeycomb_adj_black_iff]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp_all [honeycombNeighborCoord, whiteVertex]
  · rintro (h | h | h)
    · exact ⟨0, by simpa [honeycombNeighborCoord, whiteVertex] using h⟩
    · exact ⟨1, by simpa [honeycombNeighborCoord, whiteVertex] using h⟩
    · exact ⟨2, by simpa [honeycombNeighborCoord, whiteVertex] using h⟩

@[simp] private theorem sosWitness_adjWB (p q : HexCoord) :
    honeycomb.Adj (whiteVertex p) (blackVertex q) ↔
      q = p + (0, 1) ∨ q = p - (1, 0) ∨ q = p := by
  rw [honeycomb_adj_white_iff]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp_all [honeycombWhiteNeighborCoord, blackVertex]
  · rintro (h | h | h)
    · exact ⟨0, by simpa [honeycombWhiteNeighborCoord, blackVertex] using h⟩
    · exact ⟨1, by simpa [honeycombWhiteNeighborCoord, blackVertex] using h⟩
    · exact ⟨2, by simpa [honeycombWhiteNeighborCoord, blackVertex] using h⟩

private def sosWitnessSquareBond (c : Cube) (i j : Fin 3) : Fin 4 → Bond
  | 0 => (c, i)
  | 1 => (c, j)
  | 2 => (c + TiltedIsing.unitVec j, i)
  | 3 => (c + TiltedIsing.unitVec i, j)

private theorem sosWitness_squarePair_triangles_cross_ordered (c : Cube) (i j : Fin 3)
    (hij : i ≠ j) (k l : Fin 4) (hkl : k < l) :
    ∃ x ∈ projectedPlaquetteTriangles (sosWitnessSquareBond c i j k),
      ∃ y ∈ projectedPlaquetteTriangles (sosWitnessSquareBond c i j l), honeycomb.Adj x y := by
  fin_cases i <;> fin_cases j
  all_goals
    fin_cases k <;> fin_cases l <;>
      simp_all [sosWitnessSquareBond, projectedPlaquetteTriangles, plaquetteEdge,
        TiltedIsing.unitVec, diagProj] <;> omega

/-- The two projected triangle supports of physically adjacent unit faces are joined by a
honeycomb edge (Proposition 3.21 [`prop:sos-witness`]). -/
private theorem sosWitness_squarePair_triangles_cross (q r : OrientedReferenceFace)
    (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) :
    ∃ x ∈ projectedPlaquetteTriangles q.1,
      ∃ y ∈ projectedPlaquetteTriangles r.1, honeycomb.Adj x y := by
  rcases hqr.2 with ⟨c, i, j, hij, hq, hr⟩
  have hk : ∃ k : Fin 4, q.1 = sosWitnessSquareBond c i j k := by
    rcases hq with h | h | h | h
    · exact ⟨0, by simpa [sosWitnessSquareBond] using h⟩
    · exact ⟨1, by simpa [sosWitnessSquareBond] using h⟩
    · exact ⟨2, by simpa [sosWitnessSquareBond] using h⟩
    · exact ⟨3, by simpa [sosWitnessSquareBond] using h⟩
  have hl : ∃ l : Fin 4, r.1 = sosWitnessSquareBond c i j l := by
    rcases hr with h | h | h | h
    · exact ⟨0, by simpa [sosWitnessSquareBond] using h⟩
    · exact ⟨1, by simpa [sosWitnessSquareBond] using h⟩
    · exact ⟨2, by simpa [sosWitnessSquareBond] using h⟩
    · exact ⟨3, by simpa [sosWitnessSquareBond] using h⟩
  obtain ⟨k, hk⟩ := hk
  obtain ⟨l, hl⟩ := hl
  have hkl : k ≠ l := by
    intro h
    apply hqr.1
    rw [hk, hl, h]
  have hcross : ∃ x ∈ projectedPlaquetteTriangles (sosWitnessSquareBond c i j k),
      ∃ y ∈ projectedPlaquetteTriangles (sosWitnessSquareBond c i j l), honeycomb.Adj x y := by
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · exact sosWitness_squarePair_triangles_cross_ordered c i j hij k l hlt
    · obtain ⟨x, hx, y, hy, hadj⟩ :=
        sosWitness_squarePair_triangles_cross_ordered c i j hij l k hgt
      exact ⟨y, hy, x, hx, hadj.symm⟩
  rcases hcross with ⟨x, hx, y, hy, hxy⟩
  exact ⟨x, by simpa [hk] using hx, y, by simpa [hl] using hy, hxy⟩

/-- The two quotient triangles of a periodic tile obtained from one honeycomb edge. -/
private theorem sosWitness_periodicSupport_singleton_eq {n Θ₁ Θ₂ : ℕ+}
    [DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))]
    (e : HexVertex × HexVertex) (he : honeycomb.Adj e.1 e.2) :
    periodicPatternSupport n Θ₁ Θ₂ {projectPeriodicTile n Θ₁ Θ₂ e} =
      {quotientHex (diagonalLattice n Θ₁ Θ₂) e.1,
        quotientHex (diagonalLattice n Θ₁ Θ₂) e.2} := by
  classical
  calc
    periodicPatternSupport n Θ₁ Θ₂ {projectPeriodicTile n Θ₁ Θ₂ e} =
        (periodicTileEdge n Θ₁ Θ₂ (projectPeriodicTile n Θ₁ Θ₂ e)).toFinset := by
          ext z
          simp [periodicPatternSupport, periodicTileEdge, Sym2.toFinset_mk_eq]
    _ = (Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(e.1, e.2)).toFinset :=
      congrArg Sym2.toFinset (periodicTileEdge_project n Θ₁ Θ₂ e he)
    _ = {quotientHex (diagonalLattice n Θ₁ Θ₂) e.1,
          quotientHex (diagonalLattice n Θ₁ Θ₂) e.2} := by
      change (s(quotientHex (diagonalLattice n Θ₁ Θ₂) e.1,
        quotientHex (diagonalLattice n Θ₁ Θ₂) e.2)).toFinset = _
      ext z
      simp [Sym2.toFinset_mk_eq]

/-- A face's projected triangle set is the support of its periodic lozenge tile. -/
private theorem sosWitness_faceTriangle_mem_tileSupport {n Θ₁ Θ₂ : ℕ+}
    (b : Bond) (x : HexVertex) (hx : x ∈ projectedPlaquetteTriangles b) :
    quotientHex (diagonalLattice n Θ₁ Θ₂) x ∈
      periodicPatternSupport n Θ₁ Θ₂
        {projectPeriodicTile n Θ₁ Θ₂ (plaquetteEdge b.1 b.2)} := by
  classical
  let e := plaquetteEdge b.1 b.2
  have hx' : x = e.1 ∨ x = e.2 := by
    simpa [projectedPlaquetteTriangles, e] using hx
  rw [sosWitness_periodicSupport_singleton_eq (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
    e (plaquetteEdge_adj b.1 b.2)]
  rcases hx' with hx | hx <;> simp [hx]

/-- One projected face has connected triangle support, since its two triangles are adjacent
on the quotient honeycomb. -/
private theorem sosWitness_faceTileSupport_connected {n Θ₁ Θ₂ : ℕ+}
    (e : HexVertex × HexVertex) (he : honeycomb.Adj e.1 e.2) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ {projectPeriodicTile n Θ₁ Θ₂ e} : Set _)).Connected := by
  classical
  let t := projectPeriodicTile n Θ₁ Θ₂ e
  have htiles := sosWitness_periodicSupport_singleton_eq
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) e he
  have hadj : (honeycombTorus n Θ₁ Θ₂).Adj
      (quotientHex (diagonalLattice n Θ₁ Θ₂) e.1)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) e.2) :=
    (quotientHoneycomb_adj_iff _ _ _).mpr ⟨e.1, e.2, rfl, rfl, he⟩
  rw [htiles]
  have hset : (↑({quotientHex (diagonalLattice n Θ₁ Θ₂) e.1,
      quotientHex (diagonalLattice n Θ₁ Θ₂) e.2} : Finset _) : Set _) =
      ({quotientHex (diagonalLattice n Θ₁ Θ₂) e.1,
        quotientHex (diagonalLattice n Θ₁ Θ₂) e.2} : Set _) := by
    ext z
    simp
  rw [hset]
  exact SimpleGraph.induce_pair_connected_of_adj hadj

/-- Equal physical face orbits have equal projected lozenge codes. -/
private theorem sosWitness_faceProjection_eq_of_orbit_eq {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (q r : SurfacePlaquette φ.1)
    (horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((q.1.1, q.1.2), true) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((r.1.1, r.1.2), true)) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 q) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 r) := by
  let F := physicalFootprintReference φ hφ
  have hbase : (QuotientAddGroup.mk q.1.1 :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) =
      QuotientAddGroup.mk r.1.1 := congrArg (fun z => z.1.1) horbit
  have hnormal : q.1.2 = r.1.2 := congrArg (fun z => z.1.2) horbit
  have hperiod : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hbase
    rwa [interface_quotientPhysicalPeriods] at hmem
  have hface : ∃ γ ∈ physicalLattice n Θ₁ Θ₂,
      q.1.1 = r.1.1 + γ ∧ q.1.2 = r.1.2 := by
    refine ⟨q.1.1 - r.1.1, hperiod, ?_, hnormal⟩
    abel
  exact (F.projectFace_eq_iff q r).2 hface

/-- A face tile's periodic code is independent of which positive physical lift in its orbit is
used (Proposition 3.21 [`prop:sos-witness`]). -/
private theorem sosWitness_tileCode_eq_of_faceOrbit {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (t : SosStackCoverTile n Θ₁ Θ₂ φ) (q : SurfacePlaquette φ.1)
    (horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((q.1.1, q.1.2), true) = t.1) :
    sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 q) := by
  let r := sosWitnessFaceLift (hφ := hφ) t
  have hrOrbit := sosWitnessFaceLift_orbit (hφ := hφ) t
  exact (sosWitness_faceProjection_eq_of_orbit_eq (hφ := hφ) q r
    (by simpa [r, sosWitnessFaceOrientation] using horbit.trans hrOrbit.symm)).symm

/-- The physical face graph connectivity of the canonical component transfers to the induced
honeycomb graph on its projected lozenge support (Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosStackCoverComponent_honeycombConnected {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂
        ((sosStackCoverComponentFaceTiles h C).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) : Set _)).Connected := by
  classical
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let f : OrientedReferenceFace → QuotientOrientedFace Q := quotientOrientedFace Q
  let A : Set (QuotientOrientedFace Q) := f '' Interface.historyFootprint h C
  let H := Interface.quotientPhysicalFaceGraph Q
  let G := honeycombTorus n Θ₁ Θ₂
  let rep (u : ↥A) : OrientedReferenceFace := u.property.choose
  have hrep (u : ↥A) : rep u ∈ Interface.historyFootprint h C ∧ f (rep u) = u.val :=
    u.property.choose_spec
  have href (q : OrientedReferenceFace) (hq : q ∈ Interface.historyFootprint h C) :
      q ∈ Interface.orientedReferenceFaces φ.1 :=
    Interface.historyFootprint_subset h C hq
  let surfaceLift (u : ↥A) : SurfacePlaquette φ.1 := by
    let q := rep u
    have hq := href q (hrep u).1
    have hp := orientedReferenceFace_positive_of_monotone φ.1 hφ q hq
    exact ⟨q.1, by simpa using hp.2⟩
  let tile (u : ↥A) : PeriodicTile n Θ₁ Θ₂ :=
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 (surfaceLift u))
  let P (u : ↥A) : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
    periodicPatternSupport n Θ₁ Θ₂ {tile u}
  let T : Finset (PeriodicTile n Θ₁ Θ₂) :=
    (sosStackCoverComponentFaceTiles h C).image
      (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))
  have hsource : (H.induce A).Connected := by
    obtain ⟨_, ⟨_, hC⟩⟩ := Interface.sosCarriedConnected h
    exact (hC C).2
  have hP (u : ↥A) : (G.induce (P u)).Connected := by
    let q := surfaceLift u
    simpa [P, tile, q] using sosWitness_faceTileSupport_connected
      (surfacePlaquetteEdge φ.1 q) (plaquetteEdge_adj q.1.1 q.1.2)
  have hE {u v : ↥A} (huv : (H.induce A).Adj u v) :
      (G.induce (P u ∪ P v)).Connected := by
    obtain ⟨q, r, hqr, hqu, hrv⟩ := huv.2
    let qu := rep u
    let rv := rep v
    have hquOrbit : f q = f qu := hqu.trans (hrep u).2.symm
    have hrvOrbit : f r = f rv := hrv.trans (hrep v).2.symm
    have hqRef : q ∈ Interface.orientedReferenceFaces φ.1 :=
      (orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ φ.property.choose φ.1
        φ.property.choose_spec q qu hquOrbit).mpr (href qu (hrep u).1)
    have hrRef : r ∈ Interface.orientedReferenceFaces φ.1 :=
      (orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ φ.property.choose φ.1
        φ.property.choose_spec r rv hrvOrbit).mpr (href rv (hrep v).1)
    have hqpos := orientedReferenceFace_positive_of_monotone φ.1 hφ q hqRef
    have hrpos := orientedReferenceFace_positive_of_monotone φ.1 hφ r hrRef
    let qs : SurfacePlaquette φ.1 := ⟨q.1, by simpa using hqpos.2⟩
    let rs : SurfacePlaquette φ.1 := ⟨r.1, by simpa using hrpos.2⟩
    let qus : SurfacePlaquette φ.1 := surfaceLift u
    let rvs : SurfacePlaquette φ.1 := surfaceLift v
    have hqTile : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 qs) = tile u := by
      have hrepRef := href qu (hrep u).1
      have hrepPos := orientedReferenceFace_positive_of_monotone φ.1 hφ qu hrepRef
      have hqFaceEq : ((q.1.1, q.1.2), true) = q := by
        apply Prod.ext
        · rfl
        · exact hqpos.1.symm
      have hquFaceEq : ((qu.1.1, qu.1.2), true) = qu := by
        apply Prod.ext
        · rfl
        · exact hrepPos.1.symm
      have horbit : quotientOrientedFace Q ((qs.1.1, qs.1.2), true) =
          quotientOrientedFace Q ((qus.1.1, qus.1.2), true) := by
        have hquOrbit' := hquOrbit
        change quotientOrientedFace Q q = quotientOrientedFace Q qu at hquOrbit'
        rw [← hqFaceEq, ← hquFaceEq] at hquOrbit'
        simpa [qs, qus] using hquOrbit'
      simpa [tile, qus] using
        sosWitness_faceProjection_eq_of_orbit_eq (hφ := hφ) qs qus horbit
    have hrTile : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 rs) = tile v := by
      have hrepRef := href rv (hrep v).1
      have hrepPos := orientedReferenceFace_positive_of_monotone φ.1 hφ rv hrepRef
      have hrFaceEq : ((r.1.1, r.1.2), true) = r := by
        apply Prod.ext
        · rfl
        · exact hrpos.1.symm
      have hrvFaceEq : ((rv.1.1, rv.1.2), true) = rv := by
        apply Prod.ext
        · rfl
        · exact hrepPos.1.symm
      have horbit : quotientOrientedFace Q ((rs.1.1, rs.1.2), true) =
          quotientOrientedFace Q ((rvs.1.1, rvs.1.2), true) := by
        have hrvOrbit' := hrvOrbit
        change quotientOrientedFace Q r = quotientOrientedFace Q rv at hrvOrbit'
        rw [← hrFaceEq, ← hrvFaceEq] at hrvOrbit'
        simpa [rs, rvs] using hrvOrbit'
      simpa [tile, rvs] using
        sosWitness_faceProjection_eq_of_orbit_eq (hφ := hφ) rs rvs horbit
    obtain ⟨x, hx, y, hy, hxy⟩ := sosWitness_squarePair_triangles_cross q r hqr
    have hxP : quotientHex (diagonalLattice n Θ₁ Θ₂) x ∈ P u := by
      change quotientHex (diagonalLattice n Θ₁ Θ₂) x ∈
        periodicPatternSupport n Θ₁ Θ₂ {tile u}
      rw [← hqTile]
      exact sosWitness_faceTriangle_mem_tileSupport q.1 x hx
    have hyP : quotientHex (diagonalLattice n Θ₁ Θ₂) y ∈ P v := by
      change quotientHex (diagonalLattice n Θ₁ Θ₂) y ∈
        periodicPatternSupport n Θ₁ Θ₂ {tile v}
      rw [← hrTile]
      exact sosWitness_faceTriangle_mem_tileSupport r.1 y hy
    have hxyQ : G.Adj (quotientHex (diagonalLattice n Θ₁ Θ₂) x)
        (quotientHex (diagonalLattice n Θ₁ Θ₂) y) :=
      (quotientHoneycomb_adj_iff _ _ _).mpr ⟨x, y, rfl, rfl, hxy⟩
    let S := P u ∪ P v
    let inU : G.induce (P u) →g G.induce S :=
      { toFun := fun z => ⟨z.val, Or.inl z.property⟩, map_rel' := by
          intro a b hadj
          exact hadj }
    let inV : G.induce (P v) →g G.induce S :=
      { toFun := fun z => ⟨z.val, Or.inr z.property⟩, map_rel' := by
          intro a b hadj
          exact hadj }
    apply (connected_iff_exists_forall_reachable _).mpr
    let root : ↥S := ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) x, Or.inl hxP⟩
    refine ⟨root, ?_⟩
    rintro ⟨z, hz⟩
    rcases hz with hzu | hzv
    · exact ((hP u).preconnected
        ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) x, hxP⟩ ⟨z, hzu⟩).map inU
    · have hxyS : (G.induce S).Adj
          ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) x, Or.inl hxP⟩
          ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) y, Or.inr hyP⟩ :=
        hxyQ
      have hrootRefl := (hP u).preconnected
        ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) x, hxP⟩
        ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) x, hxP⟩
      have hyz := (hP v).preconnected
        ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) y, hyP⟩ ⟨z, hzv⟩
      exact (hrootRefl.map inU).trans
        ((SimpleGraph.Adj.reachable hxyS).trans (hyz.map inV))
  have hUnion := Interface.carrierUnion_connected_of_edgeUnions
    (H.induce A) G P hsource hP hE
  have hTiles : (⋃ u : ↥A, P u) =
      (periodicPatternSupport n Θ₁ Θ₂ T : Set _) := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, hz⟩ := Set.mem_iUnion.mp hz
      let tu : SosStackCoverTile n Θ₁ Θ₂ φ :=
        ⟨f (rep u), ⟨rep u, href (rep u) (hrep u).1, rfl⟩⟩
      have ht : tu ∈ sosStackCoverComponentFaceTiles h C := by
        change tu ∈ Finset.univ.filter (fun t =>
          ∃ q ∈ Interface.historyFootprint h C, f q = t.1)
        apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_univ _
        · exact ⟨rep u, (hrep u).1, rfl⟩
      have htTile :
          sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) tu = tile u := by
        have hrepRef := href (rep u) (hrep u).1
        have hrepPos := orientedReferenceFace_positive_of_monotone φ.1 hφ (rep u) hrepRef
        have hrepEq : ((rep u).1, true) = rep u := by
          apply Prod.ext
          · rfl
          · exact hrepPos.1.symm
        have horbit : quotientOrientedFace Q
            (((surfaceLift u).1.1, (surfaceLift u).1.2), true) = tu.1 := by
          change quotientOrientedFace Q ((rep u).1, true) = quotientOrientedFace Q (rep u)
          rw [hrepEq]
        simpa [tile] using sosWitness_tileCode_eq_of_faceOrbit (hφ := hφ) tu
          (surfaceLift u) horbit
      have hz' : z ∈ periodicPatternSupport n Θ₁ Θ₂ {tile u} := hz
      have hsupp : periodicPatternSupport n Θ₁ Θ₂ {tile u} ⊆
          periodicPatternSupport n Θ₁ Θ₂ T := by
        intro w hw
        exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr
          ⟨⟨f (rep u), ⟨rep u, href (rep u) (hrep u).1, rfl⟩⟩, ht, htTile⟩,
          by simpa [htTile] using hw⟩
      exact hsupp hz'
    · intro hz
      have hz' : z ∈ periodicPatternSupport n Θ₁ Θ₂ T := hz
      simp only [periodicPatternSupport, Finset.mem_coe, Finset.mem_biUnion] at hz'
      obtain ⟨t, ht, hzt⟩ := hz'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      rcases Finset.mem_filter.mp hs with ⟨_, ⟨q, hq, hqOrbit⟩⟩
      let u : ↥A := ⟨f q, q, hq, rfl⟩
      have hqRef := href q hq
      have hqPos := orientedReferenceFace_positive_of_monotone φ.1 hφ q hqRef
      have hqEq : (q.1, true) = q := by
        apply Prod.ext
        · rfl
        · exact hqPos.1.symm
      let qs : SurfacePlaquette φ.1 := ⟨q.1, by simpa using hqPos.2⟩
      have htileS : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s =
          projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 qs) := by
        have horbit : f ((qs.1.1, qs.1.2), true) = s.1 := by
          simpa [f, qs, hqPos.1, hqEq, sosWitnessFaceOrientation] using hqOrbit
        exact sosWitness_tileCode_eq_of_faceOrbit (hφ := hφ) s qs horbit
      have hqRepRef := href (rep u) (hrep u).1
      have hqRepPos := orientedReferenceFace_positive_of_monotone φ.1 hφ (rep u) hqRepRef
      have hqRepEq : ((rep u).1, true) = rep u := by
        apply Prod.ext
        · rfl
        · exact hqRepPos.1.symm
      have hqRepOrbit : f q = f (rep u) := by
        simpa [u] using (hrep u).2.symm
      have horbit : f ((qs.1.1, qs.1.2), true) =
          f (((surfaceLift u).1.1, (surfaceLift u).1.2), true) := by
        simpa [f, qs, surfaceLift, hqPos.1, hqRepPos.1, hqEq, hqRepEq] using hqRepOrbit
      have htile : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s = tile u := by
        calc
          sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s =
              projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 qs) := htileS
          _ = projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 (surfaceLift u)) :=
              sosWitness_faceProjection_eq_of_orbit_eq (hφ := hφ) qs (surfaceLift u) horbit
          _ = tile u := rfl
      have hzSupport : z ∈ P u := by
        change z ∈ periodicPatternSupport n Θ₁ Θ₂ {tile u}
        simpa [← htile] using hzt
      exact Set.mem_iUnion.mpr ⟨u, hzSupport⟩
  change (G.induce (periodicPatternSupport n Θ₁ Θ₂ T : Set _)).Connected
  rw [← hTiles]
  exact hUnion

/-- A nonempty canonical history component has excess at least two once each actual defect's
quotient-energy identity is supplied (§2.2 [`sec:enumeration`]; Proposition 3.21 [`prop:sos-witness`]).
This is the source proof's missing `E ≥ 1` input, strengthened to its stated two-square bound.
-/
theorem sosComponentTotalExcess_ge_two_of_quotientEnergy {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (hOuterIdentity : ∀ a : Interface.HistoryOuterDefect h,
      AxisDefectQuotientEnergyIdentity a.1)
    (hInnerIdentity : ∀ g : Interface.HistoryInnerDefect h,
      AxisDefectQuotientEnergyIdentity g.1) :
    2 ≤ sosComponentTotalExcess h C := by
  classical
  have hmember : ∀ d : Interface.HistoryDefect h, 2 ≤ sosHistoryMemberExcess h d := by
    intro d
    cases d with
    | inl a =>
        have hne := h.outerSupportsNonempty a.1 a.2
        obtain ⟨x, hx⟩ := hne
        have hcardNe : a.1.support.ncard ≠ 0 := Set.ncard_ne_zero_of_mem hx
        have hcard : 1 ≤ a.1.support.ncard := Nat.one_le_iff_ne_zero.mpr hcardNe
        have henergy := axisTorusDefectExcess_ge_two_support_of_quotientEnergy
          a.1 (hOuterIdentity a)
        change 2 ≤ (axisTorusDefectExcess a.1 : ℝ)
        have hcardReal : (1 : ℝ) ≤ (a.1.support.ncard : ℝ) := by exact_mod_cast hcard
        nlinarith
    | inr g =>
        have hne := h.innerSupportsNonempty g.1 g.2
        obtain ⟨x, hx⟩ := hne
        have hcardNe : g.1.support.ncard ≠ 0 := Set.ncard_ne_zero_of_mem hx
        have hcard : 1 ≤ g.1.support.ncard := Nat.one_le_iff_ne_zero.mpr hcardNe
        have henergy := axisTorusDefectExcess_ge_two_support_of_quotientEnergy
          g.1 (hInnerIdentity g)
        change 2 ≤ (axisTorusDefectExcess g.1 : ℝ)
        have hcardReal : (1 : ℝ) ≤ (g.1.support.ncard : ℝ) := by exact_mod_cast hcard
        nlinarith
  have hnonneg : ∀ d : Interface.HistoryDefect h,
      0 ≤ if d ∈ C.supp then sosHistoryMemberExcess h d else 0 := by
    intro d
    by_cases hd : d ∈ C.supp
    · simp [hd]
      linarith [hmember d]
    · simp [hd]
  obtain ⟨d, hd⟩ := C.nonempty_supp
  have hsum : sosHistoryMemberExcess h d ≤
      ∑ x : Interface.HistoryDefect h,
        if x ∈ C.supp then sosHistoryMemberExcess h x else 0 := by
    have hsingle := Finset.single_le_sum
      (s := Finset.univ)
      (f := fun x => if x ∈ C.supp then sosHistoryMemberExcess h x else 0)
      (fun x hx => hnonneg x) (Finset.mem_univ d)
    simpa [hd] using hsingle
  calc
    2 ≤ sosHistoryMemberExcess h d := hmember d
    _ ≤ ∑ x : Interface.HistoryDefect h,
          if x ∈ C.supp then sosHistoryMemberExcess h x else 0 := hsum
    _ = sosComponentTotalExcess h C :=
      (sosComponentTotalExcess_eq_sum_memberExcess h C).symm

/-- The periodic face pattern of a canonical component, with one quotient lozenge for each
physical face orbit in its history footprint (Proposition 3.21 [`prop:sos-witness`]). -/
@[expose] noncomputable def sosStackCoverComponentPeriodicTiles {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Finset (PeriodicTile n Θ₁ Θ₂) :=
  (sosStackCoverComponentFaceTiles h C).image
    (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))

/-- The actual singleton and straight-row cover of one history component, after projecting its
physical face-orbit footprint to the periodic honeycomb (Proposition 3.21 [`prop:sos-witness`]).
-/
@[expose] noncomputable def sosStackCoverComponentPeriodicPieces {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) : StackCoverPiece :=
  sosStackCoverActualPieceRow h C i

/-- Conditional torus half of `prop:sos-witness`. The only non-geometric input is the 
quotient-energy identity for the actual outer and inner defects. The connected component,
periodic face pattern, actual singleton/row cover, and multiplicity bounds are constructed from
the carried history (Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosWitness_periodic_of_quotientEnergy
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (hOuterIdentity : ∀ a : Interface.HistoryOuterDefect h,
      AxisDefectQuotientEnergyIdentity a.1)
    (hInnerIdentity : ∀ g : Interface.HistoryInnerDefect h,
      AxisDefectQuotientEnergyIdentity g.1) :
    ∃ Cw cw : ℝ, 0 < Cw ∧ 0 < cw ∧
      ∀ R L B : ℝ, 2 ≤ R → Cw * R ^ 2 ≤ L → Cw * L ≤ B →
        R ≤ cw * flatTorusSystole n Θ₁ Θ₂ →
        B * sosComponentTotalExcess h C ≤
          (sosStackCoverComponentPeriodicTiles h C).card →
        ∃ W : Finset (PeriodicTile n Θ₁ Θ₂),
          PeriodicStackWitnessConclusion n Θ₁ Θ₂ Cw cw R L B
            (surfacePlaquetteImage φ.1)
            (sosStackCoverComponentPeriodicTiles h C) W
            (sosStackCoverComponentPeriodicPieces h C) := by
  classical
  obtain ⟨Cw, cw, hCw, hcw, _, hcover, _, _⟩ :=
    periodicWitness 75 (by norm_num : (1 : ℝ) ≤ 75)
  refine ⟨Cw, cw, hCw, hcw, ?_⟩
  intro R L B hR hL hB hsys hmass
  let T := sosStackCoverComponentPeriodicTiles h C
  let pieces := sosStackCoverComponentPeriodicPieces h C
  let F := physicalFootprintReference φ hφ
  have hmatch := monotoneSurface_isPerfectMatching F.spin F.monotone F.ends
  let M := F.matching
  have hTsubset : (T : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rcases s.property with ⟨q, hq, hqOrbit⟩
    have hqpos := orientedReferenceFace_positive_of_monotone φ.1 hφ q hq
    let qs : SurfacePlaquette φ.1 := ⟨q.1, by simpa using hqpos.2⟩
    have hqFaceEq : ((q.1.1, q.1.2), true) = q := by
      apply Prod.ext
      · rfl
      · exact hqpos.1.symm
    have horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((qs.1.1, qs.1.2), true) = s.1 := by
      simpa [qs, hqpos.1, hqFaceEq, sosWitnessFaceOrientation] using hqOrbit
    have hcode := sosWitness_tileCode_eq_of_faceOrbit (hφ := hφ) s qs horbit
    have hface : surfacePlaquetteEdge φ.1 qs ∈ surfacePlaquetteImage φ.1 := ⟨qs, rfl⟩
    exact ⟨surfacePlaquetteEdge φ.1 qs, hface, hcode.symm⟩
  have hTconnected := sosStackCoverComponent_honeycombConnected h C
  have hTcover : T = Finset.univ.biUnion (fun i : SosStackCoverActualPieceIndex h C =>
      projectedPieceTiles n Θ₁ Θ₂ (pieces i)) := by
    exact sosStackCover_componentTiles_eq_chosenPieces h C
  have hbounds := sosStackCover_coverCountMultiplicity_of_quotientEnergy
    h C hOuterIdentity hInnerIdentity
  have hpieces : (Fintype.card (SosStackCoverActualPieceIndex h C) : ℝ) ≤
      75 * sosComponentTotalExcess h C := by
    simpa using hbounds.1
  have hmult : ∀ q ∈ T,
      ((Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
        q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ 75 := by
    intro q hq
    obtain ⟨s, hs, hsq⟩ := Finset.mem_image.mp hq
    let g := sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)
    have hg : Function.Injective g := sosStackCoverTileToPeriodicTile_injective
    let A := sosStackCoverIncidenceOfComponent h C
    have hfilters :
        (Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
          q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)) =
        (Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
          s ∈ A.piece i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change q ∈ projectedPieceTiles n Θ₁ Θ₂
          (sosStackCoverActualPieceRow h C i) ↔
        s ∈ sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)
      have hrow := sosStackCoverActualPieceRow_occurrence_eq h C i
      constructor
      · intro hqPiece
        rw [← hrow] at hqPiece
        obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp hqPiece
        have hsEq : s' = s := hg (heq.trans hsq.symm)
        simpa [hsEq] using hs'
      · intro hsPiece
        rw [← hrow]
        exact Finset.mem_image.mpr ⟨s, hsPiece, hsq⟩
    have hsourceMult := hbounds.2 s
    have hcard := congrArg Finset.card hfilters
    rw [hcard]
    have hsourceReal :
        ((Finset.univ.filter fun i : SosStackCoverActualPieceIndex h C =>
          s ∈ A.piece i).card : ℝ) ≤ 50 := by
      exact_mod_cast hsourceMult
    exact hsourceReal.trans (by norm_num)
  have hrows : ∀ i J, pieces i = .inr J →
      (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 := by
    intro i J hrow
    exact sosStackCoverActualPieceRow_subset h C i J hrow
  have hinj : ∀ i ∈ retainedRows pieces L, ∀ J, pieces i = .inr J →
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
    intro i hi J hrow
    exact sosStackCoverActualPieceRow_injective h C i J hrow
  have hM : ∀ e ∈ surfacePlaquetteImage φ.1,
      M.val e.1 = edgeOrientation e.1 e.2 := by
    simpa [M, F, physicalFootprintReference] using F.matching_agreement
  obtain ⟨W, hW⟩ := hcover n Θ₁ Θ₂ R L B
    (sosComponentTotalExcess h C) hR hL hB
    (by
      have hE := sosComponentTotalExcess_ge_two_of_quotientEnergy h C
        hOuterIdentity hInnerIdentity
      linarith) hsys (SosStackCoverActualPieceIndex h C)
    (surfacePlaquetteImage φ.1) hmatch.2 M hM T pieces hTsubset
    hTconnected hTcover hpieces hmult hrows hinj hmass
  exact ⟨W, by simpa [T, pieces] using hW⟩

/-!
## Statements for the conditional helpers

These are helper declarations, not the `prop:sos-witness` node. The source node also asks for
the planar enlargement, its deterministic construction, and the planar estimates; those are not
claimed here.

### `sosStackCoverComponent_honeycombConnected`

Lean statement:

```lean
theorem sosStackCoverComponent_honeycombConnected {n Θ₁ Θ₂ : ℕ+}
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (Interface.historyOverlapGraph h).ConnectedComponent):
 ((honeycombTorus n Θ₁ Θ₂).induce
 (periodicPatternSupport n Θ₁ Θ₂
 ((sosStackCoverComponentFaceTiles h C).image
 (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))): Set _)).Connected
```

Source clause mapping: fixed `h` and `C` are the source history and component (Proposition 3.21 [`prop:sos-witness`]);
the conclusion is the connectedness needed for the periodic cover, obtained from the carried
physical-face connectedness in the proof of Proposition 3.21 [`prop:sos-witness`].

### `sosComponentTotalExcess_ge_two_of_quotientEnergy`

Lean statement:

```lean
theorem sosComponentTotalExcess_ge_two_of_quotientEnergy {n Θ₁ Θ₂ : ℕ+}
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (Interface.historyOverlapGraph h).ConnectedComponent)
 (hOuterIdentity: ∀ a: Interface.HistoryOuterDefect h,
 AxisDefectQuotientEnergyIdentity a.1)
 (hInnerIdentity: ∀ g: Interface.HistoryInnerDefect h,
 AxisDefectQuotientEnergyIdentity g.1):
 2 ≤ sosComponentTotalExcess h C
```

Source clause mapping: `h` and `C` are the history and component (Proposition 3.21 [`prop:sos-witness`]); the two identity
families are proof-only conditional helper inputs for the quotient-energy
identity; the conclusion supplies the source proof's needed `E ≥ 1`, strengthened to `E ≥ 2`
using the per-defect two-square bound at §2.2 [`sec:enumeration`].

### `sosWitness_periodic_of_quotientEnergy`

Lean statement:

```lean
theorem sosWitness_periodic_of_quotientEnergy
 {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (Interface.historyOverlapGraph h).ConnectedComponent)
 (hOuterIdentity: ∀ a: Interface.HistoryOuterDefect h,
 AxisDefectQuotientEnergyIdentity a.1)
 (hInnerIdentity: ∀ g: Interface.HistoryInnerDefect h,
 AxisDefectQuotientEnergyIdentity g.1):
 ∃ Cw cw: ℝ, 0 < Cw ∧ 0 < cw ∧
 ∀ R L B: ℝ, 2 ≤ R → Cw * R ^ 2 ≤ L → Cw * L ≤ B →
 R ≤ cw * flatTorusSystole n Θ₁ Θ₂ →
 B * sosComponentTotalExcess h C ≤
 (sosStackCoverComponentPeriodicTiles h C).card →
 ∃ W: Finset (PeriodicTile n Θ₁ Θ₂),
 PeriodicStackWitnessConclusion n Θ₁ Θ₂ Cw cw R L B
 (surfacePlaquetteImage φ.1)
 (sosStackCoverComponentPeriodicTiles h C) W
 (sosStackCoverComponentPeriodicPieces h C)
```

Source clause mapping: `h` and `C` are the history and component (Proposition 3.21 [`prop:sos-witness`]); the quantified
`R,L,B` hypotheses are the source scale assumptions; the systole hypothesis is the source torus
condition `R ≤ c λ`; the mass hypothesis is `|P| ≥ B E`; and the conclusion supplies only the
periodic enlargement and periodic estimates from the source node. The two identity families are
again conditional helper inputs, not source hypotheses.

The exact source node `prop:sos-witness` has no declaration in this module: in addition to the
missing quotient-energy identity, the planar `StackWitnessConclusion` branch and the
common deterministic enlargement have not been assembled from this torus component carrier.
-/

end

end TiltedIsing.Impl.Sos
