-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprints
public import TiltedIsing.Impl.PhaseTree.ComponentConfiguration
public import TiltedIsing.Impl.Interface.ConnectedCarrierUnion

/-! # Connectedness of perturbed interface expanded footprints

Local projection geometry and the quotient tiling-closure step for
`prop:interface-perturbed-expanded-footprints` (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

private theorem interfaceCubeProjectionTriangles_eq_six (c : Cube) :
    cubeProjectionTriangles c = {
      blackVertex (diagProj c),
      whiteVertex (diagProj c - (0, 1)),
      blackVertex (diagProj c - (1, 1)),
      whiteVertex (diagProj c - (1, 1)),
      blackVertex (diagProj c - (1, 0)),
      whiteVertex (diagProj c)} := by
  classical
  ext v
  constructor
  · intro hv
    simp only [cubeProjectionTriangles, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hv
    rcases hv with ⟨⟨i, side⟩, hv⟩
    fin_cases i <;> cases side
    all_goals
      simp only [projectedPlaquetteTriangles, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · rw [hv]
        simp [cubeBoundaryBond, plaquetteEdge, diagProj, TiltedIsing.unitVec,
          blackVertex, whiteVertex] <;> omega
      · rw [hv]
        simp [cubeBoundaryBond, plaquetteEdge, diagProj, TiltedIsing.unitVec,
          blackVertex, whiteVertex] <;> omega
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h | h | h
    · rw [h, cubeProjectionTriangles]
      apply Finset.mem_biUnion.mpr
      refine ⟨(0, true), Finset.mem_univ _, ?_⟩
      simp [projectedPlaquetteTriangles, cubeBoundaryBond, plaquetteEdge,
        diagProj, TiltedIsing.unitVec, blackVertex, whiteVertex] <;> ring_nf <;> simp
    · rw [h, cubeProjectionTriangles]
      apply Finset.mem_biUnion.mpr
      refine ⟨(0, true), Finset.mem_univ _, ?_⟩
      simp [projectedPlaquetteTriangles, cubeBoundaryBond, plaquetteEdge,
        diagProj, TiltedIsing.unitVec, blackVertex, whiteVertex] <;> ring_nf <;> simp
    · rw [h, cubeProjectionTriangles]
      apply Finset.mem_biUnion.mpr
      refine ⟨(1, false), Finset.mem_univ _, ?_⟩
      simp [projectedPlaquetteTriangles, cubeBoundaryBond, plaquetteEdge,
        diagProj, TiltedIsing.unitVec, blackVertex, whiteVertex] <;> ring_nf <;> simp
    · rw [h, cubeProjectionTriangles]
      apply Finset.mem_biUnion.mpr
      refine ⟨(0, false), Finset.mem_univ _, ?_⟩
      simp [projectedPlaquetteTriangles, cubeBoundaryBond, plaquetteEdge,
        diagProj, TiltedIsing.unitVec, blackVertex, whiteVertex] <;> ring_nf <;> simp
    · rw [h, cubeProjectionTriangles]
      apply Finset.mem_biUnion.mpr
      refine ⟨(1, true), Finset.mem_univ _, ?_⟩
      simp [projectedPlaquetteTriangles, cubeBoundaryBond, plaquetteEdge,
        diagProj, TiltedIsing.unitVec, blackVertex, whiteVertex] <;> ring_nf <;> simp
    · rw [h, cubeProjectionTriangles]
      apply Finset.mem_biUnion.mpr
      refine ⟨(2, false), Finset.mem_univ _, ?_⟩
      simp [projectedPlaquetteTriangles, cubeBoundaryBond, plaquetteEdge,
        diagProj, TiltedIsing.unitVec, blackVertex, whiteVertex] <;> ring_nf <;> simp

private theorem interfaceProjectedHoneycombStep_reachable
    {n Θ₁ Θ₂ : ℕ+}
    (S : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (x y : HexVertex)
    (hx : quotientHex (diagonalLattice n Θ₁ Θ₂) x ∈ S)
    (hy : quotientHex (diagonalLattice n Θ₁ Θ₂) y ∈ S)
    (hxy : honeycomb.Adj x y) :
    ((honeycombTorus n Θ₁ Θ₂).induce S).Reachable
      ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) x, hx⟩
      ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) y, hy⟩ := by
  let G := honeycombTorus n Θ₁ Θ₂
  by_cases he : quotientHex (diagonalLattice n Θ₁ Θ₂) x =
      quotientHex (diagonalLattice n Θ₁ Θ₂) y
  · have hsub : (⟨quotientHex (diagonalLattice n Θ₁ Θ₂) x, hx⟩ : ↥S) =
        ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) y, hy⟩ := Subtype.ext he
    rw [hsub]
  · have hxyQ : G.Adj (quotientHex (diagonalLattice n Θ₁ Θ₂) x)
        (quotientHex (diagonalLattice n Θ₁ Θ₂) y) :=
      (quotientHoneycomb_adj_iff _ _ _).mpr ⟨x, y, rfl, rfl, hxy⟩
    exact SimpleGraph.Adj.reachable hxyQ

/-- The six projected triangles of one cube form a honeycomb cycle; after quotienting, collapsed
edges become zero-length steps, so its induced quotient support stays connected. -/
theorem interfaceCubeProjectionSupport_connected {n Θ₁ Θ₂ : ℕ+} (c : Cube) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) '' cubeProjectionTriangles c)).Connected := by
  classical
  let G := honeycombTorus n Θ₁ Θ₂
  let L := diagonalLattice n Θ₁ Θ₂
  let p := diagProj c
  let a := blackVertex p
  let b := whiteVertex (p - (0, 1))
  let d := blackVertex (p - (1, 1))
  let e := whiteVertex (p - (1, 1))
  let f := blackVertex (p - (1, 0))
  let g := whiteVertex p
  let S := quotientHex L '' cubeProjectionTriangles c
  have haRaw : a ∈ cubeProjectionTriangles c := by
    rw [interfaceCubeProjectionTriangles_eq_six]
    simp [a, p]
  have hbRaw : b ∈ cubeProjectionTriangles c := by
    rw [interfaceCubeProjectionTriangles_eq_six]
    simp [b, p]
  have hdRaw : d ∈ cubeProjectionTriangles c := by
    rw [interfaceCubeProjectionTriangles_eq_six]
    simp [d, p]
  have heRaw : e ∈ cubeProjectionTriangles c := by
    rw [interfaceCubeProjectionTriangles_eq_six]
    simp [e, p]
  have hfRaw : f ∈ cubeProjectionTriangles c := by
    rw [interfaceCubeProjectionTriangles_eq_six]
    simp [f, p]
  have hgRaw : g ∈ cubeProjectionTriangles c := by
    rw [interfaceCubeProjectionTriangles_eq_six]
    simp [g, p]
  have ha : quotientHex L a ∈ S := ⟨a, haRaw, rfl⟩
  have hb : quotientHex L b ∈ S := ⟨b, hbRaw, rfl⟩
  have hd : quotientHex L d ∈ S := ⟨d, hdRaw, rfl⟩
  have he : quotientHex L e ∈ S := ⟨e, heRaw, rfl⟩
  have hf : quotientHex L f ∈ S := ⟨f, hfRaw, rfl⟩
  have hg : quotientHex L g ∈ S := ⟨g, hgRaw, rfl⟩
  have hab : honeycomb.Adj a b := by
    dsimp [a, b, p]
    rw [honeycomb_adj_black_iff]
    exact ⟨0, rfl⟩
  have hbd : honeycomb.Adj b d := by
    dsimp [b, d, p]
    rw [honeycomb_adj_white_iff]
    refine ⟨1, ?_⟩
    ext <;> simp [honeycombWhiteNeighborCoord, blackVertex, whiteVertex] <;> ring
  have hde : honeycomb.Adj d e := by
    dsimp [d, e, p]
    rw [honeycomb_adj_black_iff]
    exact ⟨2, rfl⟩
  have hef : honeycomb.Adj e f := by
    dsimp [e, f, p]
    rw [honeycomb_adj_white_iff]
    refine ⟨0, ?_⟩
    ext <;> simp [honeycombWhiteNeighborCoord, blackVertex, whiteVertex] <;> ring
  have hfg : honeycomb.Adj f g := by
    dsimp [f, g, p]
    rw [honeycomb_adj_black_iff]
    refine ⟨1, ?_⟩
    simp [honeycombNeighborCoord]
  have hga : honeycomb.Adj g a := by
    dsimp [g, a, p]
    rw [honeycomb_adj_white_iff]
    exact ⟨2, rfl⟩
  have habR := interfaceProjectedHoneycombStep_reachable S a b ha hb hab
  have hbdR := interfaceProjectedHoneycombStep_reachable S b d hb hd hbd
  have hdeR := interfaceProjectedHoneycombStep_reachable S d e hd he hde
  have hefR := interfaceProjectedHoneycombStep_reachable S e f he hf hef
  have hfgR := interfaceProjectedHoneycombStep_reachable S f g hf hg hfg
  have hgaR := interfaceProjectedHoneycombStep_reachable S g a hg ha hga
  have hroot : ∀ x : ↥S, (G.induce S).Reachable ⟨quotientHex L a, ha⟩ x := by
    intro x
    obtain ⟨v, hcube0, hvx⟩ := x.property
    have hto (w : HexVertex) (hw : w ∈ cubeProjectionTriangles c)
        (hwv : quotientHex L w = quotientHex L v)
        (hpath : (G.induce S).Reachable ⟨quotientHex L a, ha⟩
          ⟨quotientHex L w, ⟨w, hw, rfl⟩⟩) :
        (G.induce S).Reachable ⟨quotientHex L a, ha⟩ x := by
      have hsub : (⟨quotientHex L w, ⟨w, hw, rfl⟩⟩ : ↥S) = x :=
        Subtype.ext (hwv.trans hvx)
      rw [hsub] at hpath
      exact hpath
    have hcube : v = a ∨ v = b ∨ v = d ∨ v = e ∨ v = f ∨ v = g := by
      simpa [interfaceCubeProjectionTriangles_eq_six, a, b, d, e, f, g, p] using hcube0
    rcases hcube with hv | hv | hv | hv | hv | hv
    · exact hto a haRaw (congrArg (quotientHex L) hv.symm)
        (SimpleGraph.Reachable.refl _)
    · exact hto b hbRaw (congrArg (quotientHex L) hv.symm) habR
    · exact hto d hdRaw (congrArg (quotientHex L) hv.symm)
        (habR.trans hbdR)
    · exact hto e heRaw (congrArg (quotientHex L) hv.symm)
        ((habR.trans hbdR).trans hdeR)
    · exact hto f hfRaw (congrArg (quotientHex L) hv.symm)
        (((habR.trans hbdR).trans hdeR).trans hefR)
    · exact hto g hgRaw (congrArg (quotientHex L) hv.symm)
        ((((habR.trans hbdR).trans hdeR).trans hefR).trans hfgR)
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨quotientHex L a, ha⟩, ?_⟩
  intro x
  exact hroot x

/-- The four bonds surrounding one common cube edge, cyclically ordered around it. -/
@[expose] def interfaceSquareEdgeBond (c : Cube) (i j : Fin 3) : Fin 4 → Bond
  | 0 => (c, i)
  | 1 => (c, j)
  | 2 => (c + TiltedIsing.unitVec j, i)
  | 3 => (c + TiltedIsing.unitVec i, j)

@[simp] private theorem interfaceConnected_adjBB (p q : HexCoord) :
    ¬ honeycomb.Adj (blackVertex p) (blackVertex q) := by
  simp [honeycomb, honeycombForward, blackVertex, whiteVertex]

@[simp] private theorem interfaceConnected_adjWW (p q : HexCoord) :
    ¬ honeycomb.Adj (whiteVertex p) (whiteVertex q) := by
  simp [honeycomb, honeycombForward, blackVertex, whiteVertex]

@[simp] private theorem interfaceConnected_adjBW (p q : HexCoord) :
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

@[simp] private theorem interfaceConnected_adjWB (p q : HexCoord) :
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

/-- Projected triangles from distinct plaquettes around a common cube edge are
honeycomb-adjacent (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceSquareEdgeTriangles_cross_ordered (c : Cube) (i j : Fin 3)
    (hij : i ≠ j) (k l : Fin 4) (hkl : k < l) :
    ∃ x ∈ projectedPlaquetteTriangles (interfaceSquareEdgeBond c i j k),
      ∃ y ∈ projectedPlaquetteTriangles (interfaceSquareEdgeBond c i j l),
        honeycomb.Adj x y := by
  fin_cases i <;> fin_cases j
  all_goals
    fin_cases k <;> fin_cases l <;>
      simp_all [interfaceSquareEdgeBond, projectedPlaquetteTriangles, plaquetteEdge,
        TiltedIsing.unitVec, diagProj] <;> omega

/-- The cross-triangle adjacency around a common cube edge, in either order. -/
theorem interfaceSquareEdgeTriangles_cross (c : Cube) (i j : Fin 3)
    (hij : i ≠ j) (k l : Fin 4) (hkl : k ≠ l) :
    ∃ x ∈ projectedPlaquetteTriangles (interfaceSquareEdgeBond c i j k),
      ∃ y ∈ projectedPlaquetteTriangles (interfaceSquareEdgeBond c i j l),
        honeycomb.Adj x y := by
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · exact interfaceSquareEdgeTriangles_cross_ordered c i j hij k l hlt
  · obtain ⟨x, hx, y, hy, hxy⟩ :=
      interfaceSquareEdgeTriangles_cross_ordered c i j hij l k hgt
    exact ⟨y, hy, x, hx, hxy.symm⟩

/-- Any two distinct faces of one cube have projected triangles joined across their common
cube edge. `side = true` names the positive face of the cube. -/
theorem interfaceAdjacentCubeFaces_cross (c : Cube) (i j : Fin 3) (hij : i ≠ j)
    (si sj : Bool) :
    ∃ x ∈ projectedPlaquetteTriangles (cubeBoundaryBond c (i, si)),
      ∃ y ∈ projectedPlaquetteTriangles (cubeBoundaryBond c (j, sj)),
        honeycomb.Adj x y := by
  fin_cases i <;> fin_cases j <;> cases si <;> cases sj <;>
    simp_all [cubeBoundaryBond, projectedPlaquetteTriangles, plaquetteEdge,
      TiltedIsing.unitVec, diagProj] <;> omega

private theorem interfaceProjectedPlaquetteTriangles_mem_cubeProjection
    (c : Cube) (face : Fin 3 × Bool) {v : HexVertex}
    (hv : v ∈ projectedPlaquetteTriangles (cubeBoundaryBond c face)) :
    v ∈ cubeProjectionTriangles c := by
  classical
  exact Finset.mem_biUnion.mpr ⟨face, Finset.mem_univ _, hv⟩

private theorem interfaceSquareEdgeBondTriangles_mem_endpointProjections
    (c : Cube) (i j : Fin 3) (hij : i ≠ j) :
    (∀ v ∈ projectedPlaquetteTriangles (interfaceSquareEdgeBond c i j 0),
      v ∈ cubeProjectionTriangles c) ∧
    (∀ v ∈ projectedPlaquetteTriangles (interfaceSquareEdgeBond c i j 1),
      v ∈ cubeProjectionTriangles c) ∧
    (∀ v ∈ projectedPlaquetteTriangles (interfaceSquareEdgeBond c i j 2),
      v ∈ cubeProjectionTriangles (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j)) ∧
    (∀ v ∈ projectedPlaquetteTriangles (interfaceSquareEdgeBond c i j 3),
      v ∈ cubeProjectionTriangles (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j)) := by
  constructor
  · intro v hv
    exact interfaceProjectedPlaquetteTriangles_mem_cubeProjection c (i, true) (by
      simpa [interfaceSquareEdgeBond, cubeBoundaryBond] using hv)
  constructor
  · intro v hv
    exact interfaceProjectedPlaquetteTriangles_mem_cubeProjection c (j, true) (by
      simpa [interfaceSquareEdgeBond, cubeBoundaryBond] using hv)
  constructor
  · intro v hv
    have hface : cubeBoundaryBond
        (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j) (i, false) =
          interfaceSquareEdgeBond c i j 2 := by
      fin_cases i <;> fin_cases j <;>
        simp [interfaceSquareEdgeBond, cubeBoundaryBond, sub_eq_add_neg,
          TiltedIsing.unitVec, Prod.add_def]
    exact interfaceProjectedPlaquetteTriangles_mem_cubeProjection
      (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j) (i, false) (hface ▸ hv)
  · intro v hv
    have hface : cubeBoundaryBond
        (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j) (j, false) =
          interfaceSquareEdgeBond c i j 3 := by
      fin_cases i <;> fin_cases j <;>
        simp [interfaceSquareEdgeBond, cubeBoundaryBond, sub_eq_add_neg,
          TiltedIsing.unitVec, Prod.add_def]
    exact interfaceProjectedPlaquetteTriangles_mem_cubeProjection
      (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j) (j, false) (hface ▸ hv)

private theorem interfaceSquareEdgeBondTriangles_mem_middleProjections
    (c : Cube) (i j : Fin 3) :
    (∀ v ∈ projectedPlaquetteTriangles (interfaceSquareEdgeBond c i j 2),
      v ∈ cubeProjectionTriangles (c + TiltedIsing.unitVec j)) ∧
    (∀ v ∈ projectedPlaquetteTriangles (interfaceSquareEdgeBond c i j 3),
      v ∈ cubeProjectionTriangles (c + TiltedIsing.unitVec i)) := by
  constructor
  · intro v hv
    exact interfaceProjectedPlaquetteTriangles_mem_cubeProjection
      (c + TiltedIsing.unitVec j) (i, true) (by
        simpa [interfaceSquareEdgeBond, cubeBoundaryBond] using hv)
  · intro v hv
    exact interfaceProjectedPlaquetteTriangles_mem_cubeProjection
      (c + TiltedIsing.unitVec i) (j, true) (by
        simpa [interfaceSquareEdgeBond, cubeBoundaryBond] using hv)

private theorem interfaceCubeFaceAdjacent_square_upper_i (c : Cube) (i j : Fin 3) :
    interfaceCubeFaceAdjacent (c + TiltedIsing.unitVec j)
      (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j) := by
  refine ⟨i, Or.inl ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [TiltedIsing.unitVec, Prod.add_def]

/-- The projections of star-adjacent cubes meet or have a honeycomb edge between them.
For edge neighbors this is the projected two-face route around their common cube edge
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceCubeProjection_supports_touch_of_starAdj {c d : Cube}
    (hcd : TiltedIsing.StarAdj c d) :
    ∃ x ∈ cubeProjectionTriangles c, ∃ y ∈ cubeProjectionTriangles d,
      x = y ∨ honeycomb.Adj x y := by
  obtain ⟨base, i, j, hij, hc, hd⟩ := TiltedIsing.Impl.starAdj_square hcd
  rcases hc with hc0 | hc1 | hc2 | hc3
  all_goals rcases hd with hd0 | hd1 | hd2 | hd3
  · subst c; subst d; exact (hcd.1 rfl).elim
  · subst c; subst d
    obtain ⟨x, hx, hy⟩ := interfaceCubeFaceAdjacent_commonProjectedTriangle
      (c := base) (d := base + TiltedIsing.unitVec i) ⟨i, Or.inl rfl⟩
    exact ⟨x, hx, x, hy, Or.inl rfl⟩
  · subst c; subst d
    obtain ⟨x, hx, hy⟩ := interfaceCubeFaceAdjacent_commonProjectedTriangle
      (c := base) (d := base + TiltedIsing.unitVec j) ⟨j, Or.inl rfl⟩
    exact ⟨x, hx, x, hy, Or.inl rfl⟩
  · subst c; subst d
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      interfaceSquareEdgeTriangles_cross base i j hij 0 2 (by decide)
    have hmem := interfaceSquareEdgeBondTriangles_mem_endpointProjections base i j hij
    exact ⟨x, hmem.1 x hx, y, hmem.2.2.1 y hy, Or.inr hxy⟩
  · subst c; subst d
    obtain ⟨x, hx, hy⟩ := interfaceCubeFaceAdjacent_commonProjectedTriangle
      (c := base) (d := base + TiltedIsing.unitVec i) ⟨i, Or.inl rfl⟩
    exact ⟨x, hy, x, hx, Or.inl rfl⟩
  · subst c; subst d; exact (hcd.1 rfl).elim
  · subst c; subst d
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      interfaceSquareEdgeTriangles_cross base i j hij 2 3 (by decide)
    have hmem := interfaceSquareEdgeBondTriangles_mem_middleProjections base i j
    exact ⟨y, hmem.2 y hy, x, hmem.1 x hx, Or.inr hxy.symm⟩
  · subst c; subst d
    obtain ⟨x, hx, hy⟩ := interfaceCubeFaceAdjacent_commonProjectedTriangle
      (c := base + TiltedIsing.unitVec i)
      (d := base + TiltedIsing.unitVec i + TiltedIsing.unitVec j)
      ⟨j, Or.inl rfl⟩
    exact ⟨x, hx, x, hy, Or.inl rfl⟩
  · subst c; subst d
    obtain ⟨x, hx, hy⟩ := interfaceCubeFaceAdjacent_commonProjectedTriangle
      (c := base) (d := base + TiltedIsing.unitVec j) ⟨j, Or.inl rfl⟩
    exact ⟨x, hy, x, hx, Or.inl rfl⟩
  · subst c; subst d
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      interfaceSquareEdgeTriangles_cross base i j hij 2 3 (by decide)
    have hmem := interfaceSquareEdgeBondTriangles_mem_middleProjections base i j
    exact ⟨x, hmem.1 x hx, y, hmem.2 y hy, Or.inr hxy⟩
  · subst c; subst d; exact (hcd.1 rfl).elim
  · subst c; subst d
    obtain ⟨x, hx, hy⟩ := interfaceCubeFaceAdjacent_commonProjectedTriangle
      (c := base + TiltedIsing.unitVec j)
      (d := base + TiltedIsing.unitVec i + TiltedIsing.unitVec j)
      (interfaceCubeFaceAdjacent_square_upper_i base i j)
    exact ⟨x, hx, x, hy, Or.inl rfl⟩
  · subst c; subst d
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      interfaceSquareEdgeTriangles_cross base i j hij 0 2 (by decide)
    have hmem := interfaceSquareEdgeBondTriangles_mem_endpointProjections base i j hij
    exact ⟨y, hmem.2.2.1 y hy, x, hmem.1 x hx, Or.inr hxy.symm⟩
  · subst c; subst d
    obtain ⟨x, hx, hy⟩ := interfaceCubeFaceAdjacent_commonProjectedTriangle
      (c := base + TiltedIsing.unitVec i)
      (d := base + TiltedIsing.unitVec i + TiltedIsing.unitVec j)
      ⟨j, Or.inl rfl⟩
    exact ⟨x, hy, x, hx, Or.inl rfl⟩
  · subst c; subst d
    obtain ⟨x, hx, hy⟩ := interfaceCubeFaceAdjacent_commonProjectedTriangle
      (c := base + TiltedIsing.unitVec j)
      (d := base + TiltedIsing.unitVec i + TiltedIsing.unitVec j)
      (interfaceCubeFaceAdjacent_square_upper_i base i j)
    exact ⟨x, hy, x, hx, Or.inl rfl⟩
  · subst c; subst d; exact (hcd.1 rfl).elim

@[expose] public def interfaceCubeStarGraph : SimpleGraph Cube where
  Adj := TiltedIsing.StarAdj
  symm := ⟨by
    intro c d h
    rcases h with ⟨hne, hd⟩
    refine ⟨hne.symm, ?_⟩
    nlinarith [hd]⟩
  loopless := ⟨by intro c h; exact h.1 rfl⟩

@[expose] public def interfaceCubeQuotientProjection {n Θ₁ Θ₂ : ℕ+} (c : Cube) :
    Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  quotientHex (diagonalLattice n Θ₁ Θ₂) '' cubeProjectionTriangles c

/-- The quotient honeycomb support of two cubes that share a face or edge is connected.
The edge case is joined by the crossed plaquette route proved above. -/
theorem interfaceCubeProjection_pair_union_connected {n Θ₁ Θ₂ : ℕ+}
    {c d : Cube} (hcd : TiltedIsing.StarAdj c d) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceCubeQuotientProjection c ∪ interfaceCubeQuotientProjection d)).Connected := by
  classical
  let G := honeycombTorus n Θ₁ Θ₂
  let A := interfaceCubeQuotientProjection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) c
  let B := interfaceCubeQuotientProjection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) d
  have hA : (G.induce A).Connected := by
    simpa [A, interfaceCubeQuotientProjection] using interfaceCubeProjectionSupport_connected c
  have hB : (G.induce B).Connected := by
    simpa [B, interfaceCubeQuotientProjection] using interfaceCubeProjectionSupport_connected d
  obtain ⟨x, hxC, y, hyC, hxy⟩ := interfaceCubeProjection_supports_touch_of_starAdj hcd
  have hx : quotientHex (diagonalLattice n Θ₁ Θ₂) x ∈ A := ⟨x, hxC, rfl⟩
  have hy : quotientHex (diagonalLattice n Θ₁ Θ₂) y ∈ B := ⟨y, hyC, rfl⟩
  have hxyQ : quotientHex (diagonalLattice n Θ₁ Θ₂) x =
        quotientHex (diagonalLattice n Θ₁ Θ₂) y ∨
      G.Adj (quotientHex (diagonalLattice n Θ₁ Θ₂) x)
        (quotientHex (diagonalLattice n Θ₁ Θ₂) y) := by
    rcases hxy with heq | hadj
    · exact Or.inl (congrArg (quotientHex (diagonalLattice n Θ₁ Θ₂)) heq)
    · exact Or.inr ((quotientHoneycomb_adj_iff _ _ _).mpr ⟨x, y, rfl, rfl, hadj⟩)
  let S := A ∪ B
  let inA : G.induce A →g G.induce S :=
    { toFun := fun z => ⟨z.1, Or.inl z.2⟩
      map_rel' := by intro u v huv; exact huv }
  let inB : G.induce B →g G.induce S :=
    { toFun := fun z => ⟨z.1, Or.inr z.2⟩
      map_rel' := by intro u v huv; exact huv }
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  let root : ↥S := ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) x, Or.inl hx⟩
  refine ⟨root, ?_⟩
  rintro ⟨z, hz⟩
  rcases hz with hza | hzb
  · exact (hA.preconnected ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) x, hx⟩
      ⟨z, hza⟩).map inA
  · have hbridge : (G.induce S).Reachable root
        ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) y, Or.inr hy⟩ := by
      rcases hxyQ with heq | hadj
      · have hsEq : root =
        (⟨quotientHex (diagonalLattice n Θ₁ Θ₂) y, Or.inr hy⟩ : ↥S) := by
          apply Subtype.ext
          exact heq
        rw [hsEq]
      · have hstep : (G.induce S).Adj root
          ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) y, Or.inr hy⟩ := hadj
        exact SimpleGraph.Adj.reachable hstep
    exact hbridge.trans ((hB.preconnected
      ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) y, hy⟩ ⟨z, hzb⟩).map inB)

/-- Any star-connected set of cubes has connected quotient honeycomb projection. This is the
path replacement used for lower columns and third-stage sign components. -/
theorem interfaceCubeProjection_union_connected_of_starConnected
    {n Θ₁ Θ₂ : ℕ+} (D : Set Cube)
    (hD : (interfaceCubeStarGraph.induce D).Connected) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (⋃ c ∈ D, interfaceCubeQuotientProjection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) c)).Connected := by
  let G := honeycombTorus n Θ₁ Θ₂
  let P : (↥D) → Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
    fun c => interfaceCubeQuotientProjection c.1
  have hP : ∀ c : ↥D, (G.induce (P c)).Connected := by
    intro c
    change ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) '' cubeProjectionTriangles c.1)).Connected
    exact interfaceCubeProjectionSupport_connected c.1
  have hUnion := carrierUnion_connected_of_edgeUnions
    (interfaceCubeStarGraph.induce D) G P hD hP
    (by
      intro a b hab
      have hStar : TiltedIsing.StarAdj a.1 b.1 := hab
      change (G.induce (P a ∪ P b)).Connected
      simpa [P] using interfaceCubeProjection_pair_union_connected hStar)
  have hset : (⋃ c : ↥D, P c) =
      ⋃ c ∈ D, interfaceCubeQuotientProjection
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) c := by
    ext v
    constructor
    · intro hv
      obtain ⟨c, hcv⟩ := Set.mem_iUnion.mp hv
      exact Set.mem_iUnion₂.mpr ⟨c.1, c.2, hcv⟩
    · intro hv
      obtain ⟨c, hc, hcv⟩ := Set.mem_iUnion₂.mp hv
      exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hcv⟩
  rw [← hset]
  exact hUnion

/-- Attach the projection of a star-connected cube family to an already connected honeycomb
region when one projected triangle is shared. This is the reusable first-exit attachment step. -/
theorem interfaceCubeProjection_union_attached {n Θ₁ Θ₂ : ℕ+}
    (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hA : ((honeycombTorus n Θ₁ Θ₂).induce A).Connected)
    (D : Set Cube) (hD : (interfaceCubeStarGraph.induce D).Connected)
    (hmeet : ∃ c ∈ D, ∃ v, v ∈ A ∧
      v ∈ interfaceCubeQuotientProjection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) c) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (A ∪ ⋃ c ∈ D,
        interfaceCubeQuotientProjection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) c)).Connected := by
  let G := honeycombTorus n Θ₁ Θ₂
  let U := ⋃ c ∈ D, interfaceCubeQuotientProjection
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) c
  have hU : (G.induce U).Connected := by
    simpa [U] using interfaceCubeProjection_union_connected_of_starConnected D hD
  obtain ⟨c, hc, v, hvA, hvC⟩ := hmeet
  have hvU : v ∈ U := Set.mem_iUnion₂.mpr ⟨c, hc, hvC⟩
  exact SimpleGraph.induce_union_connected hA.preconnected hU.preconnected ⟨v, hvA, hvU⟩

private def interfaceFaceOrbitProjection {n Θ₁ Θ₂ : ℕ+}
    (q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :
    Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  {v | v ∈ interfaceQuotientPlaquetteTriangles q.1}

private theorem interfaceFaceOrbitProjection_eq_of_lift {n Θ₁ Θ₂ : ℕ+}
    (q : OrientedReferenceFace)
    (u : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
    (hu : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = u) :
    interfaceFaceOrbitProjection u =
      quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectedPlaquetteTriangles q.1 := by
  have hbase : u.1 =
      (QuotientAddGroup.mk q.1.1, q.1.2) := (congrArg Prod.fst hu).symm
  have htri : interfaceQuotientPlaquetteTriangles u.1 =
      quotientPlaquetteTriangles q.1 := by
    rw [hbase, interfaceQuotientPlaquetteTriangles_mk]
  ext v
  rw [interfaceFaceOrbitProjection, htri]
  simp only [quotientPlaquetteTriangles, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_image]
  constructor
  · intro hv
    rcases hv with hv | hv
    · exact ⟨(plaquetteEdge q.1.1 q.1.2).1, by simp [projectedPlaquetteTriangles], hv.symm⟩
    · exact ⟨(plaquetteEdge q.1.1 q.1.2).2, by simp [projectedPlaquetteTriangles], hv.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : x = (plaquetteEdge q.1.1 q.1.2).1 ∨
        x = (plaquetteEdge q.1.1 q.1.2).2 := by
      simpa [projectedPlaquetteTriangles] using hx
    rcases hx' with hx' | hx' <;> simp [hx']

private theorem interfacePlaquetteAdj_projectionCross
    (q r : OrientedReferenceFace) (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) :
    ∃ x ∈ projectedPlaquetteTriangles q.1,
      ∃ y ∈ projectedPlaquetteTriangles r.1, honeycomb.Adj x y := by
  obtain ⟨hneq, c, i, j, hij, hq, hr⟩ := hqr
  have hk : ∃ k : Fin 4, q.1 = interfaceSquareEdgeBond c i j k := by
    rcases hq with h | h | h | h
    · exact ⟨0, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨1, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨2, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨3, by simpa [interfaceSquareEdgeBond] using h⟩
  have hl : ∃ l : Fin 4, r.1 = interfaceSquareEdgeBond c i j l := by
    rcases hr with h | h | h | h
    · exact ⟨0, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨1, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨2, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨3, by simpa [interfaceSquareEdgeBond] using h⟩
  obtain ⟨k, hk⟩ := hk
  obtain ⟨l, hl⟩ := hl
  have hkl : k ≠ l := by
    intro he
    apply hneq
    rw [hk, hl, he]
  obtain ⟨x, hx, y, hy, hxy⟩ := interfaceSquareEdgeTriangles_cross c i j hij k l hkl
  exact ⟨x, by simpa [hk] using hx, y, by simpa [hl] using hy, hxy⟩

private theorem interfaceFaceOrbitProjection_connected {n Θ₁ Θ₂ : ℕ+}
    (q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :
    ((honeycombTorus n Θ₁ Θ₂).induce (interfaceFaceOrbitProjection q)).Connected := by
  classical
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective q.1.1
  let r : OrientedReferenceFace := ((c, q.1.2), q.2)
  have hr : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = q := by
    exact Prod.ext (Prod.ext hc rfl) rfl
  rw [interfaceFaceOrbitProjection_eq_of_lift r q hr]
  have hset : quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectedPlaquetteTriangles r.1 =
      {quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge r.1.1 r.1.2).1,
       quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge r.1.1 r.1.2).2} := by
    ext v
    simp [projectedPlaquetteTriangles]
  rw [hset]
  have hadj : (honeycombTorus n Θ₁ Θ₂).Adj
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge r.1.1 r.1.2).1)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge r.1.1 r.1.2).2) :=
    (quotientHoneycomb_adj_iff _ _ _).mpr ⟨_, _, rfl, rfl, plaquetteEdge_adj _ _⟩
  exact SimpleGraph.induce_pair_connected_of_adj hadj

/-- The quotient triangle support of any connected physical reference-face patch is connected.
Each face gives one quotient honeycomb edge; physical face adjacency gives an edge between the
two carriers (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfacePhysicalFootprint_triangleSupport_connected {n Θ₁ Θ₂ : ℕ+}
    (P : Set OrientedReferenceFace)
    (hP : ((quotientPhysicalFaceGraph
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' P)).Connected) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceQuotientPatternTriangles
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' P))).Connected := by
  classical
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let H := quotientPhysicalFaceGraph Q
  let G := honeycombTorus n Θ₁ Θ₂
  let A := quotientOrientedFace Q '' P
  let f : OrientedReferenceFace → QuotientOrientedFace Q := quotientOrientedFace Q
  let F (u : ↥A) := interfaceFaceOrbitProjection u.1
  have hsingle : ∀ u : ↥A, (G.induce (F u)).Connected := by
    intro u
    exact interfaceFaceOrbitProjection_connected u.1
  have hpair : ∀ {u v : ↥A}, (H.induce A).Adj u v →
      (G.induce (F u ∪ F v)).Connected := by
    intro u v huv
    obtain ⟨hne, q, r, hqr, hqu, hrv⟩ := huv
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      interfacePlaquetteAdj_projectionCross q r hqr
    have hqx := interfaceFaceOrbitProjection_eq_of_lift q u.1 hqu
    have hry := interfaceFaceOrbitProjection_eq_of_lift r v.1 hrv
    have hxU : quotientHex (diagonalLattice n Θ₁ Θ₂) x ∈ F u := by
      change quotientHex (diagonalLattice n Θ₁ Θ₂) x ∈ interfaceFaceOrbitProjection u.1
      rw [hqx]
      exact ⟨x, hx, rfl⟩
    have hyU : quotientHex (diagonalLattice n Θ₁ Θ₂) y ∈ F v := by
      change quotientHex (diagonalLattice n Θ₁ Θ₂) y ∈ interfaceFaceOrbitProjection v.1
      rw [hry]
      exact ⟨y, hy, rfl⟩
    have hxyQ : G.Adj (quotientHex (diagonalLattice n Θ₁ Θ₂) x)
        (quotientHex (diagonalLattice n Θ₁ Θ₂) y) :=
      (quotientHoneycomb_adj_iff _ _ _).mpr ⟨x, y, rfl, rfl, hxy⟩
    let S := F u ∪ F v
    let inU : G.induce (F u) →g G.induce S :=
      { toFun := fun z => ⟨z.1, Or.inl z.2⟩
        map_rel' := by intro a b hab; exact hab }
    let inV : G.induce (F v) →g G.induce S :=
      { toFun := fun z => ⟨z.1, Or.inr z.2⟩
        map_rel' := by intro a b hab; exact hab }
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    let root : ↥S := ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) x, Or.inl hxU⟩
    refine ⟨root, ?_⟩
    rintro ⟨z, hz⟩
    rcases hz with hzU | hzV
    · exact ((hsingle u).preconnected
        ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) x, hxU⟩ ⟨z, hzU⟩).map inU
    · have hbridge : (G.induce S).Reachable root
          ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) y, Or.inr hyU⟩ :=
        SimpleGraph.Adj.reachable (show (G.induce S).Adj root
          ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) y, Or.inr hyU⟩ from hxyQ)
      exact hbridge.trans ((hsingle v).preconnected
        ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) y, hyU⟩ ⟨z, hzV⟩ |>.map inV)
  have hU := carrierUnion_connected_of_edgeUnions (H.induce A) G F
    (by simpa [H, A] using hP) hsingle hpair
  have hset : (⋃ u : ↥A, F u) = interfaceQuotientPatternTriangles A := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hv
      exact (mem_interfaceQuotientPatternTriangles_iff A v).2
        ⟨u.1, u.2, hu⟩
    · intro hv
      obtain ⟨u, huA, huv⟩ := (mem_interfaceQuotientPatternTriangles_iff A v).1 hv
      exact Set.mem_iUnion.mpr ⟨⟨u, huA⟩, huv⟩
  rw [← hset]
  exact hU

/-- Passing a reference footprint to the physical quotient and then projecting its faces gives
the same quotient triangle set as projecting the lifted footprint directly. -/
theorem interfaceQuotientPatternTriangles_image_eq {n Θ₁ Θ₂ : ℕ+}
    (P : Set OrientedReferenceFace) :
    interfaceQuotientPatternTriangles
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' P) =
      quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectedFootprintTriangleSupport P := by
  classical
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let L := diagonalLattice n Θ₁ Θ₂
  ext v
  constructor
  · intro hv
    obtain ⟨q, hq, hvq⟩ := (mem_interfaceQuotientPatternTriangles_iff _ _).mp hv
    obtain ⟨p, hp, hqp⟩ := hq
    have hprojection : v ∈ interfaceFaceOrbitProjection q := by
      change v ∈ interfaceQuotientPlaquetteTriangles q.1
      exact hvq
    rw [interfaceFaceOrbitProjection_eq_of_lift p q hqp] at hprojection
    obtain ⟨x, hx, hxv⟩ := hprojection
    refine ⟨x, ?_, hxv⟩
    exact ⟨p, hp, by simpa [projectedPlaquetteTriangles] using hx⟩
  · rintro ⟨x, hx, hxv⟩
    obtain ⟨p, hp, hface⟩ := hx
    have hxplaquette : x ∈ projectedPlaquetteTriangles p.1 := by
      simpa [projectedPlaquetteTriangles] using hface
    have hprojection : quotientHex L x ∈ interfaceFaceOrbitProjection
        (quotientOrientedFace Q p) := by
      rw [interfaceFaceOrbitProjection_eq_of_lift p
        (quotientOrientedFace Q p) rfl]
      exact ⟨x, hxplaquette, rfl⟩
    have hpq : quotientOrientedFace Q p ∈ quotientOrientedFace Q '' P :=
      ⟨p, hp, rfl⟩
    rw [← hxv]
    apply (mem_interfaceQuotientPatternTriangles_iff _ _).2
    refine ⟨quotientOrientedFace Q p, hpq, ?_⟩
    change quotientHex L x ∈ interfaceQuotientPlaquetteTriangles
      (quotientOrientedFace Q p).1
    exact hprojection

private theorem interfaceVerticalCubeStarAdj (z : Square) (k : ℤ) :
    TiltedIsing.StarAdj (z.1, z.2, k) (z.1, z.2, k + 1) := by
  constructor
  · intro h
    have hk := congrArg (fun c : Cube => c.2.2) h
    simp at hk
  · simp [TiltedIsing.StarAdj]

/-- The changed cubes of two graph configurations in a fixed vertical column are joined by
face steps. This is the interval part of the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. -/
theorem interfaceGraphChangedColumnProjection_attached {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (σ : Cube → Bool) (hσ : IsGraphConfiguration σ)
    (z : Square)
    (P : Set OrientedReferenceFace)
    (hanchor : columnReferenceFace φ.1 z ∈ P)
    (hchange : ∃ k : ℤ, σ (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k))
    (hcore : ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectedFootprintTriangleSupport P)).Connected) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | squareOfCube c = z ∧ σ c ≠ φ.1 c})).Connected ∧
    (quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectedFootprintTriangleSupport P ∩
      quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | squareOfCube c = z ∧ σ c ≠ φ.1 c}).Nonempty ∧
    ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
          projectedFootprintTriangleSupport P ∪
        quotientHex (diagonalLattice n Θ₁ Θ₂) ''
          projectCubeSet {c | squareOfCube c = z ∧ σ c ≠ φ.1 c})).Connected := by
  classical
  let G := honeycombTorus n Θ₁ Θ₂
  let L := diagonalLattice n Θ₁ Θ₂
  let A := quotientHex L '' projectedFootprintTriangleSupport P
  let a := min (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight φ.1 z)
  let b := max (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight φ.1 z)
  let rootHeight := if TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight φ.1 z
    then TiltedIsing.columnHeight φ.1 z - 1 else TiltedIsing.columnHeight φ.1 z
  let D : Set Cube := {c | squareOfCube c = z ∧ σ c ≠ φ.1 c}
  have hheight : TiltedIsing.columnHeight σ z ≠ TiltedIsing.columnHeight φ.1 z := by
    intro he
    obtain ⟨k, hk⟩ := hchange
    have hk' := (graph_spin_ne_iff_interval σ φ.1 hσ
      (graphConfiguration_of_verticalAntitone φ.1
        (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ (Classical.choose φ.property)
          φ.1 (Classical.choose_spec φ.property) 2) hφ.2.2) z k).mp hk
    rw [he, min_self, max_self] at hk'
    omega
  have hinterval (k : ℤ) :
      σ (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k) ↔ a ≤ k ∧ k < b := by
    dsimp [a, b]
    exact graph_spin_ne_iff_interval σ φ.1 hσ
      (graphConfiguration_of_verticalAntitone φ.1
        (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ (Classical.choose φ.property)
          φ.1 (Classical.choose_spec φ.property) 2) hφ.2.2) z k
  have hrootInt : a ≤ rootHeight ∧ rootHeight < b := by
    dsimp [a, b, rootHeight]
    split <;> omega
  have hrootChange : σ (z.1, z.2, rootHeight) ≠ φ.1 (z.1, z.2, rootHeight) :=
    hinterval rootHeight |>.2 hrootInt
  let rootCube : Cube := (z.1, z.2, rootHeight)
  have hrootD : rootCube ∈ D := by
    change squareOfCube rootCube = z ∧ _
    exact ⟨rfl, hrootChange⟩
  have hchangedD (k : ℤ) (hk : a ≤ k ∧ k < b) : (z.1, z.2, k) ∈ D := by
    change squareOfCube (z.1, z.2, k) = z ∧ _
    exact ⟨rfl, (hinterval k).2 hk⟩
  let leftCube : Cube := (z.1, z.2, a)
  have hleftD : leftCube ∈ D := hchangedD a ⟨le_rfl, by
    dsimp [a, b]
    omega⟩
  have hleftReach : ∀ k : ℤ, (hk : a ≤ k) → (hkb : k < b) →
      (interfaceCubeStarGraph.induce D).Reachable ⟨leftCube, hleftD⟩
        ⟨(z.1, z.2, k), hchangedD k ⟨hk, hkb⟩⟩ := by
    intro k hk
    induction k, hk using Int.leInduction with
    | base =>
        intro hkb
        exact SimpleGraph.Reachable.refl _
    | succ k hk ih =>
        intro hkb
        have hmid : (z.1, z.2, k) ∈ D := hchangedD k ⟨hk, by omega⟩
        have hnext : (z.1, z.2, k + 1) ∈ D := hchangedD (k + 1) ⟨by omega, hkb⟩
        have hstep : (interfaceCubeStarGraph.induce D).Adj
            ⟨(z.1, z.2, k), hmid⟩ ⟨(z.1, z.2, k + 1), hnext⟩ :=
          interfaceVerticalCubeStarAdj z k
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable hstep)
  have hD : (interfaceCubeStarGraph.induce D).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨⟨leftCube, hleftD⟩, ?_⟩
    rintro ⟨c, hc⟩
    rcases hc with ⟨hcZ, hcChange⟩
    rcases c with ⟨cx, cy, ck⟩
    have hcZ' : (cx, cy) = z := by simpa [squareOfCube] using hcZ
    have hcx : cx = z.1 := congrArg Prod.fst hcZ'
    have hcy : cy = z.2 := congrArg Prod.snd hcZ'
    subst cx
    subst cy
    have hcInt := (hinterval ck).mp hcChange
    have hreach := hleftReach ck hcInt.1 hcInt.2
    convert hreach using 1 <;> apply Subtype.ext <;> rfl
  let U := ⋃ c ∈ D, interfaceCubeQuotientProjection
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) c
  have hU : (G.induce U).Connected := by
    simpa [U] using interfaceCubeProjection_union_connected_of_starConnected
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) D hD
  let q := columnReferenceFace φ.1 z
  have hfaceIncident :
      cubeBoundaryBond rootCube (2, decide (TiltedIsing.columnHeight σ z <
        TiltedIsing.columnHeight φ.1 z)) = q.1 := by
    by_cases hlt : TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight φ.1 z
    · simp [q, rootCube, rootHeight, columnReferenceFace, cubeBoundaryBond, hlt,
        TiltedIsing.unitVec]
    · have hgt : TiltedIsing.columnHeight φ.1 z < TiltedIsing.columnHeight σ z := by
        omega
      simp [q, rootCube, rootHeight, columnReferenceFace, cubeBoundaryBond, hlt,
        TiltedIsing.unitVec]
  have hqTriangles : projectedPlaquetteTriangles q.1 ⊆ cubeProjectionTriangles rootCube := by
    intro x hx
    rw [hfaceIncident.symm] at hx
    exact interfaceProjectedPlaquetteTriangles_mem_cubeProjection rootCube
      (2, decide (TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight φ.1 z)) hx
  let v := (plaquetteEdge q.1.1 q.1.2).1
  have hvA : quotientHex L v ∈ A := by
    refine ⟨v, ?_, rfl⟩
    exact ⟨q, hanchor, Or.inl rfl⟩
  have hvU : quotientHex L v ∈ U := by
    simp only [U, Set.mem_iUnion, interfaceCubeQuotientProjection, Set.mem_image]
    refine ⟨rootCube, hrootD, v, hqTriangles ?_, rfl⟩
    have hvq : v ∈ projectedPlaquetteTriangles q.1 := by
      simp [v, projectedPlaquetteTriangles]
    exact hvq
  have hmeet : ∃ c ∈ D, ∃ w, w ∈ A ∧ w ∈ interfaceCubeQuotientProjection c := by
    simp only [U, Set.mem_iUnion, interfaceCubeQuotientProjection, Set.mem_image] at hvU
    obtain ⟨c, hcD, hcv⟩ := hvU
    exact ⟨c, hcD, quotientHex L v, hvA, hcv⟩
  have hAu : (G.induce (A ∪ U)).Connected :=
    interfaceCubeProjection_union_attached A hcore D hD hmeet
  have hUset : U = quotientHex L ''
      projectCubeSet {c | squareOfCube c = z ∧ σ c ≠ φ.1 c} := by
    ext w
    constructor
    · intro hw
      simp only [U, Set.mem_iUnion, interfaceCubeQuotientProjection, Set.mem_image] at hw
      obtain ⟨c, hcD, x, hx, hEq⟩ := hw
      refine ⟨x, ?_, hEq⟩
      exact ⟨c, hcD, hx⟩
    · rintro ⟨x, hx, hEq⟩
      obtain ⟨c, hcColumn, hx⟩ := hx
      simp only [U, Set.mem_iUnion, interfaceCubeQuotientProjection, Set.mem_image]
      exact ⟨c, hcColumn, x, hx, hEq⟩
  constructor
  · rw [← hUset]
    exact hU
  · constructor
    · rw [← hUset]
      exact ⟨quotientHex L v, hvA, hvU⟩
    · change (G.induce (A ∪ quotientHex L ''
        projectCubeSet {c | squareOfCube c = z ∧ σ c ≠ φ.1 c})).Connected
      rw [← hUset]
      exact hAu

/-- Adjoin an arbitrary family of connected regions to a connected core when each region meets
the core. This is the union argument used for the lower changed columns in the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. -/
theorem interfaceConnectedCore_attachedUnion {V ι : Type*} (G : SimpleGraph V)
    (A : Set V) (hA : (G.induce A).Connected) (B : ι → Set V)
    (hB : ∀ i, (G.induce (B i)).Connected)
    (hmeet : ∀ i, (A ∩ B i).Nonempty) :
    (G.induce (A ∪ ⋃ i, B i)).Connected := by
  classical
  let S := A ∪ ⋃ i, B i
  let inA : G.induce A →g G.induce S :=
    { toFun := fun x => ⟨x.1, Or.inl x.2⟩
      map_rel' := by intro u v huv; exact huv }
  let inB (i : ι) : G.induce (B i) →g G.induce S :=
    { toFun := fun x => ⟨x.1, Or.inr (Set.mem_iUnion.mpr ⟨i, x.2⟩)⟩
      map_rel' := by intro u v huv; exact huv }
  obtain ⟨root, hroot⟩ := hA.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨root, Or.inl hroot⟩, ?_⟩
  rintro ⟨v, hv⟩
  rcases hv with hvA | hvRest
  · exact (hA.preconnected ⟨root, hroot⟩ ⟨v, hvA⟩).map inA
  · obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hvRest
    obtain ⟨a, haA, haB⟩ := hmeet i
    have hrootA := (hA.preconnected ⟨root, hroot⟩ ⟨a, haA⟩).map inA
    have hBpath := (hB i).preconnected ⟨a, haB⟩ ⟨v, hvi⟩ |>.map (inB i)
    have hbridge : (G.induce S).Reachable
        (⟨a, Or.inl haA⟩ : ↥S)
        ⟨a, Or.inr (Set.mem_iUnion.mpr ⟨i, haB⟩)⟩ := by
      have heq : (⟨a, Or.inl haA⟩ : ↥S) =
          ⟨a, Or.inr (Set.mem_iUnion.mpr ⟨i, haB⟩)⟩ := by
        apply Subtype.ext
        rfl
      rw [heq]
    have hrootB := hrootA.trans hbridge
    exact hrootB.trans hBpath

/-- A changed column in either isolated lower stage has its original reference face in the
assigned footprint of that same base component. The selected lower history and its component
equivalence transport the face back to the original footprint (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedFootprint_lowerColumnAnchor
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (z : Square)
    (hchange : (∃ k : ℤ,
        interfaceRestrictedIntermediate X.lower X.verticalDefects (fun D => D = C)
          (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)) ∨
      ∃ k : ℤ,
        interfaceRestrictedOutput X.lower X.verticalDefects (fun D => D = C)
          (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)) :
    columnReferenceFace φ.1 z ∈
      (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 := by
  classical
  let keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop :=
    fun D => D = C
  let keepLower := interfaceComponents_keepLower X keep
  let h' := sosSelectedTwoStepHistory X.lower keepLower
  have hstage :
      (∃ k : ℤ, h'.intermediate (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)) ∨
      (∃ k : ℤ, h'.finalSurface (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)) := by
    rcases hchange with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      refine ⟨k, ?_⟩
      change sosSelectedIntermediate X.lower keepLower (z.1, z.2, k) ≠ _
      rw [← interfaceComponents_restrictedIntermediate_eq_sosSelected X keep]
      exact hk
    · right
      refine ⟨k, ?_⟩
      change h'.finalSurface (z.1, z.2, k) ≠ _
      rw [← interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep]
      exact hk
  obtain ⟨K, hK, -⟩ := sosColumnComponent h' z (by
    rcases hstage with hmid | hfinal
    · exact Or.inl hmid
    · obtain ⟨M, hM⟩ := φ.property
      obtain ⟨N, hN⟩ := h'.finalPeriodic
      have hgraphS := graphConfiguration_of_verticalAntitone h'.finalSurface
        (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N h'.finalSurface hN 2) h'.finalSos
      have hgraphφ := graphConfiguration_of_verticalAntitone φ.1
        (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ.1 hM 2) hφ.2.2
      obtain ⟨k, hk⟩ := hfinal
      have hheight : TiltedIsing.columnHeight h'.finalSurface z ≠
          TiltedIsing.columnHeight φ.1 z := by
        intro he
        have hinterval := (graph_spin_ne_iff_interval h'.finalSurface φ.1
          hgraphS hgraphφ z k).mp hk
        rw [he, min_self, max_self] at hinterval
        omega
      exact history_column_changed_of_height_ne h' z hheight)
  let eqv := interfaceComponents_lowerDeletion_componentEquiv X keep
  let Csub := eqv.symm K
  let Cbase := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
    (Sum.inl Csub.1)
  have hbase : Cbase = C := by
    change interfaceComponents_keepLower X keep Csub.1
    exact Csub.2
  have hqOld : columnReferenceFace φ.1 z ∈ historyFootprint X.lower Csub.1 := by
    have hfoot := interfaceComponents_lowerDeletion_componentEquiv_footprint X keep Csub
    rw [show eqv Csub = K by dsimp [Csub, eqv]; exact Equiv.apply_symm_apply _ _] at hfoot
    exact hfoot.symm ▸ hK.1
  have hmember : Sum.inl Csub.1 ∈ C.supp := by
    rw [← hbase]
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff Cbase (Sum.inl Csub.1)).mpr rfl
  exact Set.mem_iUnion₂.mpr ⟨Sum.inl Csub.1, hmember, hqOld⟩

/-- If each changed column of each graph surface is anchored in a connected core, the union of
their quotient projections is connected. The column family need not be enumerated or finite. -/
theorem interfaceChangedColumnFamilies_attached {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} (hφ : IsMonotoneSurface φ.1)
    {ι : Type*} (S : ι → Cube → Bool)
    (hS : ∀ i, IsGraphConfiguration (S i))
    (P : Set OrientedReferenceFace)
    (hanchor : ∀ i z, (∃ k : ℤ, S i (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)) →
      columnReferenceFace φ.1 z ∈ P)
    (hcore : ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectedFootprintTriangleSupport P)).Connected) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectedFootprintTriangleSupport P ∪
        quotientHex (diagonalLattice n Θ₁ Θ₂) ''
          projectCubeSet {c | ∃ i, S i c ≠ φ.1 c})).Connected := by
  classical
  let L := diagonalLattice n Θ₁ Θ₂
  let A := quotientHex L '' projectedFootprintTriangleSupport P
  let I := Σ i : ι, {z : Square // ∃ k : ℤ,
    S i (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)}
  let B : I → Set (QuotientHexVertex L) := fun j => quotientHex L ''
    projectCubeSet {c | squareOfCube c = j.2.1 ∧ S j.1 c ≠ φ.1 c}
  have hB : ∀ j, ((honeycombTorus n Θ₁ Θ₂).induce (B j)).Connected := by
    intro j
    have hcol := interfaceGraphChangedColumnProjection_attached φ hφ (S j.1)
      (hS j.1) j.2.1 P (hanchor j.1 j.2.1 j.2.2) j.2.2 hcore
    exact hcol.1
  have hmeet : ∀ j, (A ∩ B j).Nonempty := by
    intro j
    have hcol := interfaceGraphChangedColumnProjection_attached φ hφ (S j.1)
      (hS j.1) j.2.1 P (hanchor j.1 j.2.1 j.2.2) j.2.2 hcore
    exact hcol.2.1
  have hjoined := interfaceConnectedCore_attachedUnion
    (honeycombTorus n Θ₁ Θ₂) A hcore B hB hmeet
  have hcolumns : (⋃ j : I, B j) = quotientHex L ''
      projectCubeSet {c | ∃ i, S i c ≠ φ.1 c} := by
    ext v
    constructor
    · intro hv
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
      change v ∈ quotientHex L '' projectCubeSet
        {c | squareOfCube c = j.2.1 ∧ S j.1 c ≠ φ.1 c} at hj
      simp only [Set.mem_image] at hj
      obtain ⟨x, hx, hxv⟩ := hj
      change ∃ c ∈ {c | squareOfCube c = j.2.1 ∧ S j.1 c ≠ φ.1 c},
        x ∈ cubeProjectionTriangles c at hx
      obtain ⟨c, hc, hcx⟩ := hx
      refine ⟨x, ⟨c, ?_, hcx⟩, hxv⟩
      exact ⟨j.1, hc.2⟩
    · intro hv
      simp only [Set.mem_image] at hv
      obtain ⟨x, hx, hxv⟩ := hv
      change ∃ c ∈ {c | ∃ i, S i c ≠ φ.1 c}, x ∈ cubeProjectionTriangles c at hx
      obtain ⟨c, hc, hcx⟩ := hx
      obtain ⟨i, hic⟩ := hc
      let z := squareOfCube c
      have hz : ∃ k : ℤ, S i (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k) := by
        refine ⟨c.2.2, ?_⟩
        simpa [z, squareOfCube] using hic
      have hmem : quotientHex L x ∈ B ⟨i, ⟨z, hz⟩⟩ := by
        change quotientHex L x ∈ quotientHex L '' projectCubeSet
          {c | squareOfCube c = z ∧ S i c ≠ φ.1 c}
        refine ⟨x, ?_, rfl⟩
        exact ⟨c, ⟨rfl, hic⟩, hcx⟩
      rw [hxv] at hmem
      exact Set.mem_iUnion.mpr ⟨⟨i, ⟨z, hz⟩⟩, hmem⟩
  change ((honeycombTorus n Θ₁ Θ₂).induce
    (A ∪ quotientHex L '' projectCubeSet {c | ∃ i, S i c ≠ φ.1 c})).Connected
  rw [← hcolumns]
  exact hjoined

/-- The old base pattern and the projected changes of both lower isolated surfaces form a
connected quotient region (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedFootprint_lowerChangesConnected
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
    let H := interfaceRestrictedIntermediate X.lower X.verticalDefects (fun D => D = C)
    let S := interfaceRestrictedOutput X.lower X.verticalDefects (fun D => D = C)
    ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
          (projectedFootprintTriangleSupport P ∪ projectCubeSet {c | H c ≠ φ.1 c} ∪
            projectCubeSet {c | S c ≠ φ.1 c}))).Connected := by
  classical
  let keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop :=
    fun D => D = C
  let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
  let H := interfaceRestrictedIntermediate X.lower X.verticalDefects keep
  let S := interfaceRestrictedOutput X.lower X.verticalDefects keep
  let keepLower := interfaceComponents_keepLower X keep
  let selected := sosSelectedTwoStepHistory X.lower keepLower
  let stages : Bool → Cube → Bool := fun b => if b then H else S
  have hphysical := interfaceBaseFootprint_quotientConnected X C
  have hcore : ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectedFootprintTriangleSupport P)).Connected := by
    have hpattern := interfacePhysicalFootprint_triangleSupport_connected P hphysical
    rw [interfaceQuotientPatternTriangles_image_eq P] at hpattern
    exact hpattern
  have hHgraph : IsGraphConfiguration H := by
    change IsGraphConfiguration (interfaceRestrictedIntermediate X.lower X.verticalDefects keep)
    rw [interfaceComponents_restrictedIntermediate_eq_sosSelected X keep]
    exact (sosSelectedIntermediate_hmsos X.lower keepLower).1
  have hSgraph : IsGraphConfiguration S := by
    change IsGraphConfiguration (interfaceRestrictedOutput X.lower X.verticalDefects keep)
    rw [interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep]
    exact graphConfiguration_of_verticalAntitone selected.finalSurface
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ selected.finalPeriodic.choose
        selected.finalSurface selected.finalPeriodic.choose_spec 2) selected.finalSos
  have hgraphs : ∀ b, IsGraphConfiguration (stages b) := by
    intro b
    cases b <;> simp [stages, hHgraph, hSgraph]
  have hanchor : ∀ b z, (∃ k : ℤ,
      stages b (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)) → columnReferenceFace φ.1 z ∈ P := by
    intro b z hz
    cases b
    · exact interfaceExpandedFootprint_lowerColumnAnchor X C z (Or.inr (by simpa [stages] using hz))
    · exact interfaceExpandedFootprint_lowerColumnAnchor X C z (Or.inl (by simpa [stages] using hz))
  have hjoined := interfaceChangedColumnFamilies_attached hφ stages hgraphs P hanchor hcore
  have hsets : projectCubeSet {c | ∃ b : Bool, stages b c ≠ φ.1 c} =
      projectCubeSet {c | H c ≠ φ.1 c} ∪ projectCubeSet {c | S c ≠ φ.1 c} := by
    ext v
    constructor
    · intro hv
      obtain ⟨c, hc, hcv⟩ := hv
      obtain ⟨b, hb⟩ := hc
      cases b
      · exact Or.inr ⟨c, by simpa [stages] using hb, hcv⟩
      · exact Or.inl ⟨c, by simpa [stages] using hb, hcv⟩
    · intro hv
      rcases hv with ⟨c, hc, hcv⟩ | ⟨c, hc, hcv⟩
      · exact ⟨c, ⟨true, by simpa [stages] using hc⟩, hcv⟩
      · exact ⟨c, ⟨false, by simpa [stages] using hc⟩, hcv⟩
  change ((honeycombTorus n Θ₁ Θ₂).induce
    (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
      (projectedFootprintTriangleSupport P ∪ projectCubeSet {c | H c ≠ φ.1 c} ∪
        projectCubeSet {c | S c ≠ φ.1 c}))).Connected
  have hImage : quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        (projectedFootprintTriangleSupport P ∪ projectCubeSet {c | H c ≠ φ.1 c} ∪
          projectCubeSet {c | S c ≠ φ.1 c}) =
      quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectedFootprintTriangleSupport P ∪
        quotientHex (diagonalLattice n Θ₁ Θ₂) ''
          (projectCubeSet {c | H c ≠ φ.1 c} ∪ projectCubeSet {c | S c ≠ φ.1 c}) := by
    simp only [Set.image_union, Set.union_assoc]
  rw [hsets] at hjoined
  rw [hImage]
  exact hjoined

private def interfaceConnPathWithin (R : Cube → Cube → Prop) (D : Set Cube)
    (a b : Cube) : Prop :=
  Relation.ReflTransGen (fun x y => D x ∧ D y ∧ R x y) a b

private theorem interfaceConnSplitPathAtExit {R : Cube → Cube → Prop} {D : Set Cube}
    {a b : Cube} (ha : D a) (p : Relation.ReflTransGen R a b) :
    (interfaceConnPathWithin R D a b ∧ D b) ∨
      ∃ q y, interfaceConnPathWithin R D a q ∧ D q ∧ R q y ∧ ¬ D y := by
  induction p with
  | refl => exact Or.inl ⟨.refl, ha⟩
  | @tail b c p hbc ih =>
      rcases ih with ⟨hp, hb⟩ | ⟨q, y, hp, hq, hqy, hy⟩
      · by_cases hc : D c
        · exact Or.inl ⟨Relation.ReflTransGen.tail hp ⟨hb, hc, hbc⟩, hc⟩
        · exact Or.inr ⟨b, c, hp, hb, hbc, hc⟩
      · exact Or.inr ⟨q, y, hp, hq, hqy, hy⟩

private theorem interfaceConnPathWithin_forget {R : Cube → Cube → Prop} {D : Set Cube}
    {a b : Cube} (p : interfaceConnPathWithin R D a b) :
    Relation.ReflTransGen R a b := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih => exact Relation.ReflTransGen.tail ih hxy.2.2

private theorem interfaceConnPathWithin_star {R : Cube → Cube → Prop} {D : Set Cube}
    {a b : Cube} (p : interfaceConnPathWithin R D a b)
    (hR : ∀ x y, R x y → TiltedIsing.StarAdj x y) :
    Relation.ReflTransGen (fun x y => D x ∧ D y ∧ TiltedIsing.StarAdj x y) a b := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih =>
      exact Relation.ReflTransGen.tail ih ⟨hxy.1, hxy.2.1, hR x y hxy.2.2⟩

private theorem interfaceConnOccupiedPath_rel {σ : Cube → Bool} {a b : Cube}
    (ha : σ a = true) (p : OccupiedPath σ a b) :
    Relation.ReflTransGen (fun x y => TiltedIsing.StarAdj x y ∧ σ y = true) a b := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih =>
      exact Relation.ReflTransGen.tail ih ⟨hxy.2.2, hxy.2.1⟩

private theorem interfaceConnVacantPath_rel {σ : Cube → Bool} {a b : Cube}
    (ha : σ a = false) (p : VacantPath σ a b) :
    Relation.ReflTransGen (fun x y => TiltedIsing.StarAdj x y ∧ σ y = false) a b := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih =>
      exact Relation.ReflTransGen.tail ih ⟨hxy.2.2, hxy.2.1⟩

/-- In each sign, no-bubble paths to the end slabs leave the same-sign disagreement set.
The exit cube has the input sign in both surfaces; this is the torus first-exit step in
the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. -/
theorem interfacePerturbedExpandedFootprint_signComponentExit
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {I S : Cube → Bool}
    (hI : I ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hNB : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M I)
    (hT : tetris 2 I = S) (c : Cube) (hchange : I c ≠ S c) :
    (I c = true ∧ S c = false ∧
      ∃ q y, I q = true ∧ S q = false ∧
        Relation.ReflTransGen
          (fun x y => {z | I z = true ∧ I z ≠ S z} x ∧
            {z | I z = true ∧ I z ≠ S z} y ∧ TiltedIsing.StarAdj x y) c q ∧
        TiltedIsing.StarAdj q y ∧ I y = true ∧ S y = true) ∨
    (I c = false ∧ S c = true ∧
      ∃ q y, I q = false ∧ S q = true ∧
        Relation.ReflTransGen
          (fun x y => {z | I z = false ∧ I z ≠ S z} x ∧
            {z | I z = false ∧ I z ≠ S z} y ∧ TiltedIsing.StarAdj x y) c q ∧
        TiltedIsing.StarAdj q y ∧ I y = false ∧ S y = false) := by
  have hslab := tetris_preserves_slabs n Θ₁ Θ₂ M I hI 2
  cases hi : I c with
  | false =>
      have hs : S c = true := by
        cases hs : S c <;> simp_all
      have hc : I c = false ∧ I c ≠ S c := ⟨hi, by simp [hi, hs]⟩
      obtain ⟨d, p, hd⟩ := bubbleFree_vacantPath hNB hi
      have hdI : I d = false := by
        induction p with
        | refl => exact hi
        | @tail a b p hab ih => exact hab.2.1
      have hdT : tetris 2 I d = false := hslab.2 d hd
      have hdS : S d = false := by simpa [hT] using hdT
      let D : Set Cube := {z | I z = false ∧ I z ≠ S z}
      have hpRel := interfaceConnVacantPath_rel hi p
      have hexit := interfaceConnSplitPathAtExit (R := fun x y =>
        TiltedIsing.StarAdj x y ∧ I y = false) (D := D) hc hpRel
      have hEnd : ¬ D d := by
        change ¬ (I d = false ∧ I d ≠ S d)
        simp [hdI, hdS]
      rcases hexit with ⟨hp, hdD⟩ | ⟨q, y, hp, hqD, hqy, hyD⟩
      · exact False.elim (hEnd hdD)
      · have hyI : I y = false := hqy.2
        have hyS : S y = false := by
          have heq : I y = S y := by
            by_contra hne
            exact hyD ⟨hyI, hne⟩
          exact heq ▸ hyI
        have hqS : S q = true := by
          cases hsq : S q
          · exact False.elim (hqD.2 (hqD.1.trans hsq.symm))
          · rfl
        exact Or.inr ⟨rfl, hs, q, y, hqD.1, hqS,
          interfaceConnPathWithin_star hp (fun _ _ h => h.1),
          hqy.1, hyI, hyS⟩
  | true =>
      have hs : S c = false := by
        cases hs : S c <;> simp_all
      have hc : I c = true ∧ I c ≠ S c := ⟨hi, by simp [hi, hs]⟩
      obtain ⟨d, p, hd⟩ := bubbleFree_occupiedPath hNB hi
      have hdI : I d = true := by
        induction p with
        | refl => exact hi
        | @tail a b p hab ih => exact hab.2.1
      have hdT : tetris 2 I d = true := hslab.1 d hd
      have hdS : S d = true := by simpa [hT] using hdT
      let D : Set Cube := {z | I z = true ∧ I z ≠ S z}
      have hpRel := interfaceConnOccupiedPath_rel hi p
      have hexit := interfaceConnSplitPathAtExit (R := fun x y =>
        TiltedIsing.StarAdj x y ∧ I y = true) (D := D) hc hpRel
      have hEnd : ¬ D d := by
        change ¬ (I d = true ∧ I d ≠ S d)
        simp [hdI, hdS]
      rcases hexit with ⟨hp, hdD⟩ | ⟨q, y, hp, hqD, hqy, hyD⟩
      · exact False.elim (hEnd hdD)
      · have hyI : I y = true := hqy.2
        have hyS : S y = true := by
          have heq : I y = S y := by
            by_contra hne
            exact hyD ⟨hyI, hne⟩
          exact heq ▸ hyI
        have hqS : S q = false := by
          cases hsq : S q
          · rfl
          · exact False.elim (hqD.2 (hqD.1.trans hsq.symm))
        exact Or.inl ⟨rfl, hs, q, y, hqD.1, hqS,
          interfaceConnPathWithin_star hp (fun _ _ h => h.1),
          hqy.1, hyI, hyS⟩

/-- If a quotient lozenge pattern is obtained by selecting reference faces that
touch a connected set of triangles, its full triangle support is connected.
Each selected lozenge contributes its other endpoint by one honeycomb edge.
This is the final closure step in the source connectedness argument
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfacePatternSupport_connected_of_incidentTriangles
    {n Θ₁ Θ₂ : ℕ+}
    (T : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hT : ((honeycombTorus n Θ₁ Θ₂).induce T).Connected)
    (hTsub : T ⊆ interfaceQuotientPatternTriangles W)
    (hnear : ∀ v ∈ interfaceQuotientPatternTriangles W,
      ∃ u ∈ T, u = v ∨ (honeycombTorus n Θ₁ Θ₂).Adj u v) :
    ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles W)).Connected := by
  let G := honeycombTorus n Θ₁ Θ₂
  let S := interfaceQuotientPatternTriangles W
  obtain ⟨root, hroot⟩ := hT.nonempty
  have hrootS : root ∈ S := hTsub hroot
  let inc : (G.induce T) →g (G.induce S) :=
    { toFun := fun x => ⟨x.1, hTsub x.2⟩
      map_rel' := by intro a b hab; exact hab }
  have hrootEq : inc ⟨root, hroot⟩ = ⟨root, hrootS⟩ := by
    apply Subtype.ext
    rfl
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨root, hrootS⟩, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨u, hu, huv | huv⟩ := hnear v hv
  · have hp := (hT.preconnected ⟨root, hroot⟩ ⟨u, hu⟩).map inc
    have hend : inc ⟨u, hu⟩ = ⟨v, hv⟩ := by
      apply Subtype.ext
      exact huv
    simpa only [hrootEq, hend] using hp
  · have hp := (hT.preconnected ⟨root, hroot⟩ ⟨u, hu⟩).map inc
    have hstep : (G.induce S).Adj (⟨u, hTsub hu⟩) ⟨v, hv⟩ := huv
    rw [hrootEq] at hp
    exact hp.trans (SimpleGraph.Adj.reachable hstep)

/-- The triangles selected by the quotient tiling closure lie at graph distance
at most one from its input triangles. This follows directly from the two
endpoints of each selected reference face (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem interfaceReferenceTilingClosure_quotientTriangle_neighborhood
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (S : Set HexVertex) :
    ∀ v ∈ interfaceQuotientPatternTriangles
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          interfaceReferenceTilingClosure φ.1 S),
      ∃ u ∈ quotientHex (diagonalLattice n Θ₁ Θ₂) '' S,
        u = v ∨ (honeycombTorus n Θ₁ Θ₂).Adj u v := by
  intro v hv
  obtain ⟨q, hq, hvq⟩ := (mem_interfaceQuotientPatternTriangles_iff _ _).mp hv
  obtain ⟨r, hr, hqr⟩ := hq
  obtain ⟨u, huq, huS⟩ := hr.2
  have hvq' := hvq
  rw [← hqr] at hvq'
  have hrface : (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r).1 =
      (QuotientAddGroup.mk r.1.1, r.1.2) := rfl
  rw [hrface, interfaceQuotientPlaquetteTriangles_mk r.1] at hvq'
  have hve : v = quotientHex (diagonalLattice n Θ₁ Θ₂)
        (plaquetteEdge r.1.1 r.1.2).1 ∨
      v = quotientHex (diagonalLattice n Θ₁ Θ₂)
        (plaquetteEdge r.1.1 r.1.2).2 := by
    simpa [quotientPlaquetteTriangles] using hvq'
  have hue : quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈
      interfaceQuotientPlaquetteTriangles
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r).1 :=
    quotientHex_mem_interfaceQuotientPlaquetteTriangles r.1 u huq
  rw [hrface, interfaceQuotientPlaquetteTriangles_mk r.1] at hue
  have hue' : quotientHex (diagonalLattice n Θ₁ Θ₂) u =
        quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge r.1.1 r.1.2).1 ∨
      quotientHex (diagonalLattice n Θ₁ Θ₂) u =
        quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge r.1.1 r.1.2).2 := by
    simpa [quotientPlaquetteTriangles] using hue
  have hedge : (honeycombTorus n Θ₁ Θ₂).Adj
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge r.1.1 r.1.2).1)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge r.1.1 r.1.2).2) :=
    (quotientHoneycomb_adj_iff _ _ _).mpr ⟨_, _, rfl, rfl,
      plaquetteEdge_adj r.1.1 r.1.2⟩
  refine ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) u, ⟨u, huS, rfl⟩, ?_⟩
  rcases hve with hve | hve <;> rcases hue' with hue | hue
  · left
    exact hue.trans hve.symm
  · right
    rw [hue, hve]
    exact hedge.symm
  · right
    rw [hue, hve]
    exact hedge
  · left
    exact hue.trans hve.symm

/-- The input region used before the reference tiling closure in `Q_C`.
This is the connectedness target of the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. -/
def interfaceExpandedFootprintInput
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    Set HexVertex :=
  let keep := fun D => D = C
  projectedFootprintTriangleSupport
      (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 ∪
    projectCubeSet {c | interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
    projectCubeSet {c | interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
    projectCubeSet {c | interfaceRestrictedInterface X keep c ≠ φ.1 c}

/-- Once the pre-closure triangle region is connected, the actual expanded
reference pattern has connected quotient support. This separates the final
tiling-closure step from the lower-column and no-bubble attachment argument
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedFootprint_connected_of_inputSupport
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (hinput : ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) '' interfaceExpandedFootprintInput X C)).Connected) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceQuotientPatternTriangles
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          interfaceExpandedFootprint X C))).Connected := by
  let T := quotientHex (diagonalLattice n Θ₁ Θ₂) '' interfaceExpandedFootprintInput X C
  let W := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    interfaceExpandedFootprint X C
  have hTsub : T ⊆ interfaceQuotientPatternTriangles W := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨q, hq, hqu⟩ :=
      interfaceReferenceTilingClosure_covers hφ (interfaceExpandedFootprintInput X C) hu
    apply (mem_interfaceQuotientPatternTriangles_iff W
      (quotientHex (diagonalLattice n Θ₁ Θ₂) u)).2
    refine ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
      ⟨q, hq, rfl⟩, ?_⟩
    have htriangle : u ∈ projectedPlaquetteTriangles q.1 := by
      simpa [projectedPlaquetteTriangles] using hqu
    exact quotientHex_mem_interfaceQuotientPlaquetteTriangles q.1 u htriangle
  have hnear := interfaceReferenceTilingClosure_quotientTriangle_neighborhood
    φ (interfaceExpandedFootprintInput X C)
  exact interfacePatternSupport_connected_of_incidentTriangles T W hinput hTsub hnear

end TiltedIsing.Impl.Interface
end
