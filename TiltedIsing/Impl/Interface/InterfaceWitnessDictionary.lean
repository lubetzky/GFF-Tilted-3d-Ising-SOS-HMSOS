-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyCover
public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargementSpec

/-! # Reference faces, quotient tiles and quotient triangles

The dictionary between the three descriptions of a reference lozenge of the physical torus used by
the witness enlargement: the quotient oriented face (`InterfaceFaceOf`), its quotient tile
(`faceTile`), and its two quotient triangles.  A face is carried by a set of edges of the diagonal
torus (`InterfaceFaceCarriedBy`) exactly when its tile edge belongs to the set; the triangle
footprint of the faces carried by a pattern of reference lozenges is the triangle support of the
pattern.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

local instance witnessDictTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

local instance witnessDictQuotientDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+}

theorem mem_periodicPatternSupport_iff {T : Finset (PeriodicTile n Θ₁ Θ₂)}
    {v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} :
    v ∈ periodicPatternSupport n Θ₁ Θ₂ T ↔ ∃ t ∈ T, v ∈ periodicTileEdge n Θ₁ Θ₂ t := by
  simp [periodicPatternSupport, periodicTileEdge, Sym2.mem_iff]

/-- The two quotient triangles of the face orbit of `q` are the endpoints of its tile edge. -/
theorem faceTriangles_iff_tileEdge (q : OrientedReferenceFace)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    v ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q).1 ↔
      v ∈ periodicTileEdge n Θ₁ Θ₂ (faceTile n Θ₁ Θ₂ q) := by
  have h1 : interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q).1 =
      quotientPlaquetteTriangles q.1 := interfaceQuotientPlaquetteTriangles_mk q.1
  rw [h1]
  have h2 := periodicTileEdge_project n Θ₁ Θ₂ (plaquetteEdge q.1.1 q.1.2)
    (plaquetteEdge_adj _ _)
  have h3 : periodicTileEdge n Θ₁ Θ₂ (faceTile n Θ₁ Θ₂ q) =
      Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂))
        s(((plaquetteEdge q.1.1 q.1.2).1), ((plaquetteEdge q.1.1 q.1.2).2)) := h2
  rw [h3]
  simp [quotientPlaquetteTriangles, Sym2.mem_iff]

/-- The two endpoints of the quotient of a planar honeycomb edge are distinct. -/
theorem quotientHex_ne_of_adj {e : HexVertex × HexVertex} (he : honeycomb.Adj e.1 e.2) :
    quotientHex (diagonalLattice n Θ₁ Θ₂) e.1 ≠ quotientHex (diagonalLattice n Θ₁ Θ₂) e.2 := by
  intro heq
  have hadj : (quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).Adj
      (quotientHex (diagonalLattice n Θ₁ Θ₂) e.1) (quotientHex (diagonalLattice n Θ₁ Θ₂) e.2) :=
    (quotientHoneycomb_adj_iff (diagonalLattice n Θ₁ Θ₂) _ _).2 ⟨e.1, e.2, rfl, rfl, he⟩
  rw [heq] at hadj
  exact (quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).loopless.1 _ hadj

section Faces

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- A face whose tile belongs to `W` is carried by the pattern of `W`. -/
theorem carried_of_tile_mem (s : SosStackCoverTile n Θ₁ Θ₂ φ)
    {W : Finset (PeriodicTile n Θ₁ Θ₂)}
    (hs : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s ∈ W) :
    InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W) s.1 := by
  obtain ⟨q, hq, hqs⟩ := s.2
  have htile := tileMap_eq_faceTile (hφ := hφ) s hq hqs
  refine ⟨periodicTileEdge n Θ₁ Θ₂ (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s),
    ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨_, hs, rfl⟩
  · intro v hv
    rw [htile] at hv
    have := (faceTriangles_iff_tileEdge (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q v).mpr hv
    rw [hqs] at this
    exact this

/-- If a face is carried by a pattern of reference lozenges, its two triangles lie in the triangle
support of the pattern. -/
theorem triangles_subset_of_carried (s : SosStackCoverTile n Θ₁ Θ₂ φ)
    {W : Finset (PeriodicTile n Θ₁ Θ₂)}
    (hW : (↑W : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hc : InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W) s.1)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hv : v ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) s.1.1) :
    v ∈ periodicPatternSupport n Θ₁ Θ₂ W := by
  obtain ⟨q, hq, hqs⟩ := s.2
  obtain ⟨e, he, hecar⟩ := hc
  obtain ⟨t, htW, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨e', ⟨p, rfl⟩, rfl⟩ := hW htW
  have hadj : honeycomb.Adj (surfacePlaquetteEdge φ.1 p).1 (surfacePlaquetteEdge φ.1 p).2 :=
    plaquetteEdge_adj _ _
  have hedge := periodicTileEdge_project n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 p) hadj
  -- the two endpoints of the tile edge of `t` lie in the two triangles of the face
  have hcard : (interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) s.1.1).card =
      2 := by
    rw [← hqs]
    exact (interfaceQuotientPlaquetteTriangles_mk (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q.1).trans
      rfl ▸ quotientPlaquetteTriangles_card q.1
  have hne := quotientHex_ne_of_adj (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) hadj
  set a := quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge φ.1 p).1
  set b := quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge φ.1 p).2
  have ha : a ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) s.1.1 :=
    hecar a (by rw [hedge]; simp [a, Sym2.mem_iff])
  have hb : b ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) s.1.1 :=
    hecar b (by rw [hedge]; simp [b, Sym2.mem_iff])
  have hpair : interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) s.1.1 =
      {a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [Finset.mem_singleton.mp hx]; exact hb
    · rw [hcard, Finset.card_pair hne]
  rw [hpair] at hv
  rw [mem_periodicPatternSupport_iff]
  refine ⟨projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 p), htW, ?_⟩
  rw [hedge]
  rcases Finset.mem_insert.mp hv with rfl | hv
  · simp [a, Sym2.mem_iff]
  · rw [Finset.mem_singleton.mp hv]; simp [b, Sym2.mem_iff]

end Faces

end
end TiltedIsing.Impl.Interface
end
