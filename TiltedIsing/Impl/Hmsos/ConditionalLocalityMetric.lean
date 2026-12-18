-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicDiameter
public import TiltedIsing.Impl.Lozenge.TorusLocality

import Mathlib.Tactic

@[expose] public section
namespace TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Lozenge SimpleGraph
open scoped Classical

private def localityCoordL1 (p q : HexCoord) : ℕ :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

private def localityOrientation (i : ℕ) (hi : i < 3) : Fin 3 := ⟨i, hi⟩

private theorem localityNatAbsStepRight (a b : ℤ) (h : a < b) :
    (a + 1 - b).natAbs + 1 = (a - b).natAbs := by
  have h₁ : ((a - b).natAbs : ℤ) = b - a := by
    rw [show a - b = -(b - a) by omega, Int.ofNat_natAbs_of_nonpos (by omega)]
    omega
  have h₂ : ((a + 1 - b).natAbs : ℤ) = b - (a + 1) := by
    rw [show a + 1 - b = -(b - (a + 1)) by omega,
      Int.ofNat_natAbs_of_nonpos (by omega)]
    omega
  exact_mod_cast (show (a + 1 - b).natAbs + 1 = (a - b).natAbs by omega)

private theorem localityNatAbsStepLeft (a b : ℤ) (h : b < a) :
    (a - 1 - b).natAbs + 1 = (a - b).natAbs := by
  have h₁ : ((a - b).natAbs : ℤ) = a - b := by
    rw [Int.ofNat_natAbs_of_nonneg (by omega)]
  have h₂ : ((a - 1 - b).natAbs : ℤ) = a - 1 - b := by
    rw [Int.ofNat_natAbs_of_nonneg (by omega)]
  exact_mod_cast (show (a - 1 - b).natAbs + 1 = (a - b).natAbs by omega)

private theorem honeycomb_black_walk_length_le {p q : HexCoord} :
    ∃ w : honeycomb.Walk (blackVertex p) (blackVertex q),
      w.length ≤ 2 * localityCoordL1 p q := by
  classical
  have aux : ∀ N (p q : HexCoord), localityCoordL1 p q = N →
      ∃ w : honeycomb.Walk (blackVertex p) (blackVertex q), w.length ≤ 2 * N := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro p q hN
      by_cases hxy : p.1 = q.1
      · by_cases hyy : p.2 = q.2
        · have hpq : p = q := Prod.ext hxy hyy
          subst q
          exact ⟨Walk.nil, by simp [hN]⟩
        · by_cases hlt : p.2 < q.2
          · let p' : HexCoord := (p.1, p.2 + 1)
            have hdec : localityCoordL1 p' q + 1 = localityCoordL1 p q := by
              dsimp [localityCoordL1, p']
              have ha := localityNatAbsStepRight p.2 q.2 hlt
              have hx : (p.1 - q.1).natAbs = 0 := by simp [hxy]
              omega
            have hltN : localityCoordL1 p' q < N := by omega
            obtain ⟨tail, htail⟩ := ih _ hltN p' q rfl
            have first : honeycomb.Adj (blackVertex p) (whiteVertex p) := by
              apply (honeycomb_adj_black_iff p _).2
              exact ⟨localityOrientation 2 (by omega), by simp [honeycombNeighborCoord, localityOrientation]⟩
            have second : honeycomb.Adj (whiteVertex p) (blackVertex p') := by
              apply (honeycomb_adj_white_iff p _).2
              exact ⟨localityOrientation 0 (by omega), by simp [p', honeycombWhiteNeighborCoord, localityOrientation, Prod.add_def]⟩
            let head : honeycomb.Walk (blackVertex p) (blackVertex p') :=
              Walk.cons first (Walk.cons second Walk.nil)
            refine ⟨head.append tail, ?_⟩
            rw [Walk.length_append]
            simp [head]
            omega
          · have hgt : q.2 < p.2 := by omega
            let p' : HexCoord := (p.1, p.2 - 1)
            have hdec : localityCoordL1 p' q + 1 = localityCoordL1 p q := by
              dsimp [localityCoordL1, p']
              have ha := localityNatAbsStepLeft p.2 q.2 hgt
              have hx : (p.1 - q.1).natAbs = 0 := by simp [hxy]
              omega
            have hltN : localityCoordL1 p' q < N := by omega
            obtain ⟨tail, htail⟩ := ih _ hltN p' q rfl
            have first : honeycomb.Adj (blackVertex p) (whiteVertex (p.1, p.2 - 1)) := by
              apply (honeycomb_adj_black_iff p _).2
              exact ⟨localityOrientation 0 (by omega), by simp [honeycombNeighborCoord, localityOrientation, Prod.sub_def]⟩
            have second : honeycomb.Adj (whiteVertex (p.1, p.2 - 1)) (blackVertex p') := by
              apply (honeycomb_adj_white_iff (p.1, p.2 - 1) _).2
              exact ⟨localityOrientation 2 (by omega), by simp [p', honeycombWhiteNeighborCoord, localityOrientation, Prod.sub_def]⟩
            let head : honeycomb.Walk (blackVertex p) (blackVertex p') :=
              Walk.cons first (Walk.cons second Walk.nil)
            refine ⟨head.append tail, ?_⟩
            rw [Walk.length_append]
            simp [head]
            omega
      · by_cases hlt : p.1 < q.1
        · let p' : HexCoord := (p.1 + 1, p.2)
          have hdec : localityCoordL1 p' q + 1 = localityCoordL1 p q := by
            dsimp [localityCoordL1, p']
            have ha := localityNatAbsStepRight p.1 q.1 hlt
            omega
          have hltN : localityCoordL1 p' q < N := by omega
          obtain ⟨tail, htail⟩ := ih _ hltN p' q rfl
          have first : honeycomb.Adj (blackVertex p) (whiteVertex (p.1 + 1, p.2)) := by
            apply (honeycomb_adj_black_iff p _).2
            exact ⟨localityOrientation 1 (by omega), by simp [honeycombNeighborCoord, localityOrientation, Prod.add_def]⟩
          have second : honeycomb.Adj (whiteVertex (p.1 + 1, p.2)) (blackVertex p') := by
            apply (honeycomb_adj_white_iff (p.1 + 1, p.2) _).2
            exact ⟨localityOrientation 2 (by omega), by simp [p', honeycombWhiteNeighborCoord, localityOrientation, Prod.sub_def]⟩
          let head : honeycomb.Walk (blackVertex p) (blackVertex p') :=
            Walk.cons first (Walk.cons second Walk.nil)
          refine ⟨head.append tail, ?_⟩
          rw [Walk.length_append]
          simp [head]
          omega
        · have hgt : q.1 < p.1 := by omega
          let p' : HexCoord := (p.1 - 1, p.2)
          have hdec : localityCoordL1 p' q + 1 = localityCoordL1 p q := by
            dsimp [localityCoordL1, p']
            have ha := localityNatAbsStepLeft p.1 q.1 hgt
            omega
          have hltN : localityCoordL1 p' q < N := by omega
          obtain ⟨tail, htail⟩ := ih _ hltN p' q rfl
          have first : honeycomb.Adj (blackVertex p) (whiteVertex p) := by
            apply (honeycomb_adj_black_iff p _).2
            exact ⟨localityOrientation 2 (by omega), by simp [honeycombNeighborCoord, localityOrientation]⟩
          have second : honeycomb.Adj (whiteVertex p) (blackVertex p') := by
            apply (honeycomb_adj_white_iff p _).2
            exact ⟨localityOrientation 1 (by omega), by simp [p', honeycombWhiteNeighborCoord, localityOrientation, Prod.sub_def]⟩
          let head : honeycomb.Walk (blackVertex p) (blackVertex p') :=
            Walk.cons first (Walk.cons second Walk.nil)
          refine ⟨head.append tail, ?_⟩
          rw [Walk.length_append]
          simp [head]
          omega
  obtain ⟨w, hw⟩ := aux _ p q rfl
  exact ⟨w, hw⟩

private theorem honeycomb_vertex_walk_length_le {v w : HexVertex} :
    ∃ p : honeycomb.Walk v w,
      p.length ≤ 2 * localityCoordL1 v.1 w.1 + 2 := by
  classical
  rcases v with ⟨p, b⟩
  rcases w with ⟨q, c⟩
  have hmid := honeycomb_black_walk_length_le (p := p) (q := q)
  obtain ⟨mid, hmid⟩ := hmid
  have hstart : ∃ a : honeycomb.Walk (p, b) (blackVertex p), a.length ≤ 1 := by
    cases b
    · have hadj : honeycomb.Adj (p, false) (blackVertex p) := by
        change honeycomb.Adj (whiteVertex p) (blackVertex p)
        apply (honeycomb_adj_white_iff p _).2
        exact ⟨⟨2, by omega⟩, by simp [honeycombWhiteNeighborCoord, blackVertex, Prod.add_def]⟩
      exact ⟨hadj.toWalk, by simp⟩
    · exact ⟨Walk.nil, by simp [blackVertex]⟩
  have hend : ∃ a : honeycomb.Walk (blackVertex q) (q, c), a.length ≤ 1 := by
    cases c
    · have hadj : honeycomb.Adj (blackVertex q) (q, false) := by
        change honeycomb.Adj (blackVertex q) (whiteVertex q)
        apply (honeycomb_adj_black_iff q _).2
        exact ⟨⟨2, by omega⟩, by simp [honeycombNeighborCoord, whiteVertex, Prod.add_def]⟩
      exact ⟨hadj.toWalk, by simp⟩
    · exact ⟨Walk.nil, by simp [blackVertex]⟩
  obtain ⟨start, hstart⟩ := hstart
  obtain ⟨finish, hfinish⟩ := hend
  refine ⟨start.append (mid.append finish), ?_⟩
  change _ ≤ 2 * localityCoordL1 p q + 2
  rw [Walk.length_append, Walk.length_append]
  change start.length + (mid.length + finish.length) ≤ 2 * localityCoordL1 p q + 2
  omega

/-- On a planar lift, graph distance and flat distance for honeycomb triangle anchors
are comparable up to the two endpoint half-hexagons. The lower bound follows because one edge
has unit anchor length; the upper bound uses the coordinate path above. This is the lifted
comparison required and used to transfer boundary distance to footprint diameter
(the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosHoneycombLiftMetricComparison {v w : HexVertex} :
    ∃ p : honeycomb.Walk v w,
      (p.length : ℝ) ≤
          6 * periodDistance true (latticePoint v.1 - latticePoint w.1) 0 + 2 ∧
        periodDistance true (latticePoint v.1 - latticePoint w.1) 0 ≤ p.length := by
  obtain ⟨p, hp⟩ := honeycomb_vertex_walk_length_le (v := v) (w := w)
  have hcoords : (localityCoordL1 v.1 w.1 : ℝ) =
      coordinateLength (latticePoint v.1 - latticePoint w.1) := by
    simp [localityCoordL1, coordinateLength, latticePoint, Int.natCast_natAbs]
  have hcoordflat : coordinateLength (latticePoint v.1 - latticePoint w.1) ≤
      3 * periodDistance true (latticePoint v.1 - latticePoint w.1) 0 := by
    have h := (periodDistance_comparison true
      (latticePoint v.1 - latticePoint w.1) 0).1
    simp only [sub_zero] at h
    nlinarith
  have hpR : (p.length : ℝ) ≤ 2 * (localityCoordL1 v.1 w.1 : ℝ) + 2 := by
    exact_mod_cast hp
  have hlen := honeycomb_walk_anchor_length p
  have hlenR : |v.1.1 - w.1.1| + |v.1.2 - w.1.2| ≤ (p.length : ℝ) := by
    exact_mod_cast hlen
  have hflatle : periodDistance true (latticePoint v.1 - latticePoint w.1) 0 ≤
      |v.1.1 - w.1.1| + |v.1.2 - w.1.2| := by
    have h := (periodDistance_comparison true
      (latticePoint v.1 - latticePoint w.1) 0).2
    simpa [coordinateLength, latticePoint] using h
  refine ⟨p, ?_, hflatle.trans hlenR⟩
  rw [hcoords] at hpR
  nlinarith [hcoordflat]

theorem hmsosHoneycombTorusWalk_flat_le {n Θ₁ Θ₂ : ℕ+}
    {v w : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : (honeycombTorus n Θ₁ Θ₂).Walk v w) :
    flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v)
      (quotientTriangleAnchor n Θ₁ Θ₂ w) ≤ p.length := by
  induction p with
  | nil => simp [flatTorusDist]
  | @cons a b c h p ih =>
    have hab := quotientHoneycomb_adj_anchor_dist_le_one n Θ₁ Θ₂ h
    have ht := dist_triangle
      (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ a))
      (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ b))
      (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ c))
    change flatTorusDist n Θ₁ Θ₂ _ _ ≤
      flatTorusDist n Θ₁ Θ₂ _ _ + flatTorusDist n Θ₁ Θ₂ _ _ at ht
    rw [Walk.length_cons]
    calc
      flatTorusDist n Θ₁ Θ₂
          (quotientTriangleAnchor n Θ₁ Θ₂ a) (quotientTriangleAnchor n Θ₁ Θ₂ c) ≤
          flatTorusDist n Θ₁ Θ₂
            (quotientTriangleAnchor n Θ₁ Θ₂ a) (quotientTriangleAnchor n Θ₁ Θ₂ b) +
          flatTorusDist n Θ₁ Θ₂
            (quotientTriangleAnchor n Θ₁ Θ₂ b) (quotientTriangleAnchor n Θ₁ Θ₂ c) := ht
      _ ≤ (1 : ℝ) + (p.length : ℝ) := add_le_add hab ih
      _ = (p.length : ℝ) + 1 := by ring
      _ = ((p.length + 1 : ℕ) : ℝ) := by simp

/-- A quotient honeycomb graph ball bounds the flat distance between its triangle anchors.
The estimate follows by realizing the graph distance with a walk and summing the unit flat
displacement of each honeycomb edge. -/
theorem hmsosHoneycombTorus_anchorDist_le_of_mem_ball {n Θ₁ Θ₂ : ℕ+}
    {v o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} {r : ℕ}
    (hv : v ∈ (honeycombTorus n Θ₁ Θ₂).ball o (r : ℕ∞)) :
    flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v)
      (quotientTriangleAnchor n Θ₁ Θ₂ o) ≤ r := by
  let G := honeycombTorus n Θ₁ Θ₂
  change G.edist v o < (r : ℕ∞) at hv
  have hfinite : G.edist v o ≠ ⊤ := ne_top_of_lt hv
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hfinite
  have hlen : p.length < r := by
    have hlt : (p.length : ℕ∞) < (r : ℕ∞) := hp.trans_lt hv
    exact ENat.natCast_lt_natCast.mp hlt
  calc
    flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v)
        (quotientTriangleAnchor n Θ₁ Θ₂ o) ≤ p.length :=
      hmsosHoneycombTorusWalk_flat_le p
    _ ≤ r := by exact_mod_cast hlen.le

/-- Points in the anchor region of vertices contained in a graph ball stay within the
corresponding radius, plus the two-unit anchor collar, of the ball center. -/
theorem hmsosQuotientAnchorRegion_dist_le_of_ball {n Θ₁ Θ₂ : ℕ+}
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hV : ∀ v ∈ V, v ∈ (honeycombTorus n Θ₁ Θ₂).ball o (r : ℕ∞))
    {x : FlatDiagonalTorus n Θ₁ Θ₂}
    (hx : x ∈ quotientAnchorRegion n Θ₁ Θ₂ V) :
    flatTorusDist n Θ₁ Θ₂ x (quotientTriangleAnchor n Θ₁ Θ₂ o) ≤ (r : ℝ) + 2 := by
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
  rw [flatTorusBall_eq_dist] at hxv
  change flatTorusDist n Θ₁ Θ₂ x (quotientTriangleAnchor n Θ₁ Θ₂ v) < 2 at hxv
  have hvo := hmsosHoneycombTorus_anchorDist_le_of_mem_ball (hV v hv)
  have htriangle := dist_triangle
    (orthonormalTorusEquiv n Θ₁ Θ₂ x)
    (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v))
    (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ o))
  change flatTorusDist n Θ₁ Θ₂ x (quotientTriangleAnchor n Θ₁ Θ₂ o) ≤
      flatTorusDist n Θ₁ Θ₂ x (quotientTriangleAnchor n Θ₁ Θ₂ v) +
        flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v)
          (quotientTriangleAnchor n Θ₁ Θ₂ o) at htriangle
  have hsum : flatTorusDist n Θ₁ Θ₂ x (quotientTriangleAnchor n Θ₁ Θ₂ v) +
      flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ v)
        (quotientTriangleAnchor n Θ₁ Θ₂ o) ≤ (r : ℝ) + 2 := by
    linarith
  exact htriangle.trans hsum

/-- A quotient anchor region over a graph ball has flat diameter at most twice the ball radius,
plus the two anchor collars. The conclusion is in the quotient flat metric; a one-unit covering
representative loss is added when converting it to `HasFlatDiameter`. -/
theorem hmsosQuotientAnchorRegion_pair_dist_le_of_ball {n Θ₁ Θ₂ : ℕ+}
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hV : ∀ v ∈ V, v ∈ (honeycombTorus n Θ₁ Θ₂).ball o (r : ℕ∞))
    {x y : FlatDiagonalTorus n Θ₁ Θ₂}
    (hx : x ∈ quotientAnchorRegion n Θ₁ Θ₂ V)
    (hy : y ∈ quotientAnchorRegion n Θ₁ Θ₂ V) :
    flatTorusDist n Θ₁ Θ₂ x y ≤ 2 * (r : ℝ) + 4 := by
  have hx' := hmsosQuotientAnchorRegion_dist_le_of_ball V o r hV hx
  have hy' := hmsosQuotientAnchorRegion_dist_le_of_ball V o r hV hy
  have htriangle := dist_triangle
    (orthonormalTorusEquiv n Θ₁ Θ₂ x)
    (orthonormalTorusEquiv n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ o))
    (orthonormalTorusEquiv n Θ₁ Θ₂ y)
  change flatTorusDist n Θ₁ Θ₂ x y ≤
    flatTorusDist n Θ₁ Θ₂ x (quotientTriangleAnchor n Θ₁ Θ₂ o) +
      flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ o) y at htriangle
  have hsymm : flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ o) y ≤
      (r : ℝ) + 2 := by
    have heq : flatTorusDist n Θ₁ Θ₂
        (quotientTriangleAnchor n Θ₁ Θ₂ o) y =
        flatTorusDist n Θ₁ Θ₂ y (quotientTriangleAnchor n Θ₁ Θ₂ o) := by
      unfold flatTorusDist
      exact dist_comm _ _
    rw [heq]
    exact hy'
  calc
    flatTorusDist n Θ₁ Θ₂ x y ≤
      flatTorusDist n Θ₁ Θ₂ x (quotientTriangleAnchor n Θ₁ Θ₂ o) +
        flatTorusDist n Θ₁ Θ₂ (quotientTriangleAnchor n Θ₁ Θ₂ o) y := htriangle
    _ ≤ (r + 2) + (r + 2) := add_le_add hx' hsymm
    _ = 2 * (r : ℝ) + 4 := by ring

/-- A flat quotient distance bound gives covering representatives with a one-unit loss. The
loss comes from choosing a representative of the quotient difference with norm less than its
quotient norm plus one. -/
theorem hmsosFlatWithin_of_flatTorusDist_le {n Θ₁ Θ₂ : ℕ+}
    {p q : FlatDiagonalTorus n Θ₁ Θ₂} {D : ℝ}
    (h : flatTorusDist n Θ₁ Θ₂ p q ≤ D) :
    FlatWithin n Θ₁ Θ₂ p q (D + 1) := by
  let L := orthonormalPeriodLattice n Θ₁ Θ₂
  let p' := orthonormalTorusEquiv n Θ₁ Θ₂ p
  let q' := orthonormalTorusEquiv n Θ₁ Θ₂ q
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective p'
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective q'
  let d := (QuotientAddGroup.mk (u - v) : GeometryPlane ⧸ L)
  have hnorm : ‖d‖ ≤ D := by
    change dist p' q' ≤ D at h
    rw [← hu, ← hv, dist_eq_norm, ← QuotientAddGroup.mk_sub] at h
    exact h
  obtain ⟨z, hzclass, hznorm⟩ := QuotientAddGroup.exists_norm_mk_lt d
    (show (0 : ℝ) < 1 by norm_num)
  have hzle : ‖z‖ ≤ D + 1 := by
    have hshift : ‖d‖ + 1 ≤ D + 1 := by linarith
    exact (le_of_lt (hznorm.trans_le hshift))
  let x := diagonalEuclideanEquiv.symm u
  let y := diagonalEuclideanEquiv.symm u - diagonalEuclideanEquiv.symm z
  have hx : flatTorusProjection n Θ₁ Θ₂ x = p := by
    apply (orthonormalTorusEquiv n Θ₁ Θ₂).injective
    change (QuotientAddGroup.mk (diagonalEuclideanEquiv x) :
      GeometryPlane ⧸ L) = p'
    simpa [x] using hu
  have hyclass : (QuotientAddGroup.mk (u - z) : GeometryPlane ⧸ L) = q' := by
    calc
      _ = (QuotientAddGroup.mk u : GeometryPlane ⧸ L) -
          QuotientAddGroup.mk z := by rw [← QuotientAddGroup.mk_sub]
      _ = (QuotientAddGroup.mk u : GeometryPlane ⧸ L) -
          QuotientAddGroup.mk (u - v) := by rw [hzclass]
      _ = QuotientAddGroup.mk v := by
        rw [← QuotientAddGroup.mk_sub]
        congr 1
        abel
      _ = q' := hv
  have hy : flatTorusProjection n Θ₁ Θ₂ y = q := by
    apply (orthonormalTorusEquiv n Θ₁ Θ₂).injective
    change (QuotientAddGroup.mk (diagonalEuclideanEquiv y) :
      GeometryPlane ⧸ L) = q'
    rw [show diagonalEuclideanEquiv y = u - z by
      change diagonalEuclideanEquiv
        (diagonalEuclideanEquiv.symm u - diagonalEuclideanEquiv.symm z) = _
      rw [map_sub]
      simp]
    exact hyclass
  have hxE : diagonalEuclideanEquiv x = u := by simp [x]
  have hyE : diagonalEuclideanEquiv y = u - z := by
    change diagonalEuclideanEquiv
      (diagonalEuclideanEquiv.symm u - diagonalEuclideanEquiv.symm z) = _
    rw [map_sub]
    simp
  have hdist : periodDistance true x y = ‖z‖ := by
    rw [periodDistance_eq_orthonormal_dist, hxE, hyE, dist_eq_norm]
    rw [show u - (u - z) = z by abel]
  exact ⟨x, y, hx, hy, hdist ▸ hzle⟩

/-- Turn pairwise flat quotient distance bounds into the source's covering definition of
`HasFlatDiameter`. -/
theorem hmsosHasFlatDiameter_of_flatDist {n Θ₁ Θ₂ : ℕ+}
    (P : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (D : ℝ)
    (h : ∀ p ∈ P, ∀ q ∈ P, flatTorusDist n Θ₁ Θ₂ p q ≤ D) :
    HasFlatDiameter n Θ₁ Θ₂ P (D + 1) := by
  intro p hp q hq
  exact hmsosFlatWithin_of_flatTorusDist_le (h p hp q hq)

/-- Graph distance and flat anchor distance are comparable on the honeycomb torus, including
periodic wraparound. The upper estimate chooses a covering representative within one unit of the
quotient distance; the additive eight absorbs this approximation and the two endpoint
half-hexagons. This is the quotient form of the comparison. -/
theorem hmsosHoneycombTorusMetricComparison (n Θ₁ Θ₂ : ℕ+)
    {v w : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} :
    ∃ p : (honeycombTorus n Θ₁ Θ₂).Walk v w,
      (p.length : ℝ) ≤ 6 * flatTorusDist n Θ₁ Θ₂
        (quotientTriangleAnchor n Θ₁ Θ₂ v) (quotientTriangleAnchor n Θ₁ Θ₂ w) + 8 ∧
      flatTorusDist n Θ₁ Θ₂
        (quotientTriangleAnchor n Θ₁ Θ₂ v) (quotientTriangleAnchor n Θ₁ Θ₂ w) ≤ p.length := by
  classical
  obtain ⟨a, ha⟩ := quotientHex_surjective (diagonalLattice n Θ₁ Θ₂) v
  obtain ⟨b, hb⟩ := quotientHex_surjective (diagonalLattice n Θ₁ Θ₂) w
  let u := diagonalEuclideanEquiv (latticePoint a.1) -
    diagonalEuclideanEquiv (latticePoint b.1)
  have hflat : flatTorusDist n Θ₁ Θ₂
      (quotientTriangleAnchor n Θ₁ Θ₂ v) (quotientTriangleAnchor n Θ₁ Θ₂ w) =
        ‖(QuotientAddGroup.mk u : GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂)‖ := by
    rw [← ha, ← hb, quotientTriangleAnchor_projection,
      quotientTriangleAnchor_projection]
    change dist (orthonormalTorusEquiv n Θ₁ Θ₂
        (flatTorusProjection n Θ₁ Θ₂ (latticePoint a.1)))
      (orthonormalTorusEquiv n Θ₁ Θ₂
        (flatTorusProjection n Θ₁ Θ₂ (latticePoint b.1))) = _
    rw [orthonormalTorusEquiv_projection, orthonormalTorusEquiv_projection]
    rw [dist_eq_norm]
    congr 1
  obtain ⟨z, hzclass, hznorm⟩ := QuotientAddGroup.exists_norm_mk_lt
    (QuotientAddGroup.mk u : GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂)
    (show (0 : ℝ) < 1 by norm_num)
  have hperiod : z - u ∈ orthonormalPeriodLattice n Θ₁ Θ₂ := by
    apply QuotientAddGroup.eq_iff_sub_mem.mp
    exact hzclass
  change z - u ∈ ((diagonalLattice n Θ₁ Θ₂).map realHexHom).map
    diagonalEuclideanEquiv.toLinearEquiv.toAddMonoidHom at hperiod
  obtain ⟨y, hy, hmap⟩ := AddSubgroup.mem_map.mp hperiod
  obtain ⟨d, hd, hreal⟩ := AddSubgroup.mem_map.mp hy
  have hmap' : diagonalEuclideanEquiv (realHex d) = z - u := by
    calc
      diagonalEuclideanEquiv (realHex d) = diagonalEuclideanEquiv (realHexHom d) := by rfl
      _ = diagonalEuclideanEquiv y := congrArg diagonalEuclideanEquiv hreal
      _ = z - u := hmap
  have hz : z = diagonalEuclideanEquiv
      (latticePoint a.1 - latticePoint b.1 + realHex d) := by
    calc
      z = (z - u) + u := by abel
      _ = diagonalEuclideanEquiv (realHex d) + u := by rw [hmap']
      _ = diagonalEuclideanEquiv (latticePoint a.1 - latticePoint b.1 + realHex d) := by
        change diagonalEuclideanEquiv (realHex d) +
          (diagonalEuclideanEquiv (latticePoint a.1) -
            diagonalEuclideanEquiv (latticePoint b.1)) = _
        rw [map_add, map_sub]
        abel_nf
  have hnorm : ‖z‖ <
      flatTorusDist n Θ₁ Θ₂
        (quotientTriangleAnchor n Θ₁ Θ₂ v) (quotientTriangleAnchor n Θ₁ Θ₂ w) + 1 := by
    rw [hflat]
    exact hznorm
  let b' : HexVertex := (b.1 - d, b.2)
  have hcoord : latticePoint a.1 - latticePoint b'.1 =
      latticePoint a.1 - latticePoint b.1 + realHex d := by
    ext <;> simp [b', latticePoint, realHex, Prod.sub_def, Prod.add_def] <;> ring
  have hrepDist : periodDistance true (latticePoint a.1 - latticePoint b'.1) 0 = ‖z‖ := by
    rw [periodDistance_eq_orthonormal_dist, dist_eq_norm, hcoord, hz]
    rw [map_zero, sub_zero]
  have hendpoint : quotientHex (diagonalLattice n Θ₁ Θ₂) b' = w := by
    rw [← hb]
    apply (quotientHex_eq_iff (diagonalLattice n Θ₁ Θ₂) b' b).2
    constructor
    · change (b.1 - d) - b.1 ∈ diagonalLattice n Θ₁ Θ₂
      have hneg := (diagonalLattice n Θ₁ Θ₂).neg_mem hd
      simpa [Prod.sub_def, sub_eq_add_neg, add_comm] using hneg
    · rfl
  obtain ⟨p, hpUpper, hpLower⟩ :=
    hmsosHoneycombLiftMetricComparison (v := a) (w := b')
  let f : honeycomb →g honeycombTorus n Θ₁ Θ₂ := {
    toFun := quotientHex (diagonalLattice n Θ₁ Θ₂)
    map_rel' := by
      intro x y hxy
      exact (quotientHoneycomb_adj_iff (diagonalLattice n Θ₁ Θ₂) _ _).mpr
        ⟨x, y, rfl, rfl, hxy⟩ }
  have hstart : quotientHex (diagonalLattice n Θ₁ Θ₂) a = v := ha
  let qpath : (honeycombTorus n Θ₁ Θ₂).Walk v w :=
    (p.map f).copy hstart hendpoint
  have hsame : qpath.length = p.length := by
    simp [qpath, Walk.length_copy, Walk.length_map]
  have hbound : (qpath.length : ℝ) ≤ 6 *
      flatTorusDist n Θ₁ Θ₂
        (quotientTriangleAnchor n Θ₁ Θ₂ v) (quotientTriangleAnchor n Θ₁ Θ₂ w) + 8 := by
    rw [hsame]
    rw [hrepDist] at hpUpper
    linarith
  exact ⟨qpath, hbound, hmsosHoneycombTorusWalk_flat_le qpath⟩

end TiltedIsing.Impl.Hmsos
end
