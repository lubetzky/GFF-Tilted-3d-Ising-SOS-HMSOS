-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusExactSector
public import TiltedIsing.Impl.Dimers.PatternAlgebraIdentity

/-! # Finite bipartite coordinates for the physical honeycomb torus

The fixed black and white orderings at eq. (4.8) [`eq:signed-canonical-sum`].
This is a coordinate presentation of the quotient honeycomb,
with no change to its triangles, edges, or perfect matchings.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers
noncomputable section
open scoped Classical

local instance coordinateSites (n Θ₁ Θ₂ : ℕ+) : Fintype (DiagonalTorus n Θ₁ Θ₂) :=
  Fintype.ofFinite _

/-- Fixed common order of the black and white torus coordinates,
§4.1 [`sec:history-image-law`]. -/
def exactSectorCoordinateIndex (n Θ₁ Θ₂ : ℕ+) :
    Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) ≃ DiagonalTorus n Θ₁ Θ₂ :=
  (Fintype.equivFin _).symm

/-- Coordinate endpoints of one orientation-labelled black edge,
§4.1 [`sec:history-image-law`]. -/
def exactSectorEdgePair (n Θ₁ Θ₂ : ℕ+)
    (b : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂))) (r : Fin 3) :=
  (b, (exactSectorCoordinateIndex n Θ₁ Θ₂).symm
    (quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
      (exactSectorCoordinateIndex n Θ₁ Θ₂ b, true) r).1)

/-- The finite graph presentation of the existing physical torus, in
the fixed coordinate orders (§4.1 [`sec:history-image-law`]). Positive physical periods
make the three neighbours distinct. -/
def exactSectorBipartiteGraph (n Θ₁ Θ₂ : ℕ+) :
    FiniteBipartiteGraph (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) where
  edges := Finset.univ.image (fun p :
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) × Fin 3 =>
        exactSectorEdgePair n Θ₁ Θ₂ p.1 p.2)

/-- No geometric direction is merged by the coordinate presentation. -/
theorem exactSectorEdgePair_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (fun p :
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) × Fin 3 =>
        exactSectorEdgePair n Θ₁ Θ₂ p.1 p.2) := by
  rintro ⟨b,r⟩ ⟨b',r'⟩ h
  have hb : b = b' := congrArg Prod.fst h
  subst b'
  have hw := congrArg (fun e => exactSectorCoordinateIndex n Θ₁ Θ₂ e.2) h
  simp only [exactSectorEdgePair, Equiv.apply_symm_apply] at hw
  have he : quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
      (exactSectorCoordinateIndex n Θ₁ Θ₂ b, true) r =
      quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
        (exactSectorCoordinateIndex n Θ₁ Θ₂ b, true) r' :=
    Prod.ext hw (by simp [quotientNeighbor])
  exact Prod.ext rfl (quotientNeighbor_injective_positive n Θ₁ Θ₂ _ he)

/-- Every edge in the coordinate graph has a unique geometric direction. -/
theorem exactSectorBipartiteGraph_mem (n Θ₁ Θ₂ : ℕ+)
    (p : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) ×
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂))) :
    p ∈ (exactSectorBipartiteGraph n Θ₁ Θ₂).edges ↔
      ∃ r, exactSectorEdgePair n Θ₁ Θ₂ p.1 r = p := by
  constructor
  · intro hp
    obtain ⟨⟨b,r⟩,_,hr⟩ := Finset.mem_image.mp hp
    have hb : b = p.1 := congrArg Prod.fst hr
    exact ⟨r,hb ▸ hr⟩
  · rintro ⟨r,hr⟩
    exact Finset.mem_image.mpr ⟨(p.1,r),Finset.mem_univ _,hr⟩

/-- The orientation of a coordinate edge. Nonedges receive zero only
to extend the kernel to its full matrix index set; all pattern and
matching uses below are on graph edges (§4.1 [`sec:history-image-law`]). -/
def exactSectorPairOrientation (n Θ₁ Θ₂ : ℕ+)
    (p : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) ×
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂))) : Fin 3 :=
  if h : ∃ r, exactSectorEdgePair n Θ₁ Θ₂ p.1 r = p then Classical.choose h else 0

/-- The total orientation extension recovers every actual edge label. -/
theorem exactSectorPairOrientation_edge (n Θ₁ Θ₂ : ℕ+)
    (b : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂))) (r : Fin 3) :
    exactSectorPairOrientation n Θ₁ Θ₂ (exactSectorEdgePair n Θ₁ Θ₂ b r) = r := by
  have h : ∃ s, exactSectorEdgePair n Θ₁ Θ₂
      (exactSectorEdgePair n Θ₁ Θ₂ b r).1 s = exactSectorEdgePair n Θ₁ Θ₂ b r := ⟨r,rfl⟩
  unfold exactSectorPairOrientation
  rw [dif_pos h]
  exact congrArg Prod.snd (exactSectorEdgePair_injective n Θ₁ Θ₂
    (show exactSectorEdgePair n Θ₁ Θ₂ (b,Classical.choose h).1 (b,Classical.choose h).2 =
      exactSectorEdgePair n Θ₁ Θ₂ (b,r).1 (b,r).2 from Classical.choose_spec h))

/-- Recover the edge endpoints from the chosen direction on graph edges. -/
theorem exactSectorPairOrientation_spec (n Θ₁ Θ₂ : ℕ+)
    (p : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) ×
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)))
    (hp : p ∈ (exactSectorBipartiteGraph n Θ₁ Θ₂).edges) :
    exactSectorEdgePair n Θ₁ Θ₂ p.1 (exactSectorPairOrientation n Θ₁ Θ₂ p) = p := by
  obtain ⟨r,hr⟩ := (exactSectorBipartiteGraph_mem n Θ₁ Θ₂ p).mp hp
  have hb : (exactSectorEdgePair n Θ₁ Θ₂ p.1 r).1 = p.1 := rfl
  rw [← hr, exactSectorPairOrientation_edge]
  rfl

/-- A matching in the torus gives a permutation matching in its
finite coordinate graph. The permutation is conjugated by the same
ordering on both colours (eq. (4.8) [`eq:signed-canonical-sum`]). -/
def exactSectorMatchingToBipartite (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    BipartitePerfectMatching (exactSectorBipartiteGraph n Θ₁ Θ₂) := by
  let e := exactSectorCoordinateIndex n Θ₁ Θ₂
  let σ := e.trans ((torusBlackToWhiteEquiv n Θ₁ Θ₂ M).trans e.symm)
  refine ⟨σ,?_⟩
  intro b
  apply Finset.mem_image.mpr
  refine ⟨(b,M.orientation (e b,true)),Finset.mem_univ _,?_⟩
  dsimp only [exactSectorEdgePair]
  apply Prod.ext
  · rfl
  change e.symm (quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
    (e b,true) (M.orientation (e b,true))).1 = e.symm (M.mate (e b,true)).1
  rw [← M.orientation_spec]

/-- The coordinate permutation reads the original matching mate map. -/
theorem exactSectorMatchingToBipartite_apply (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (b : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂))) :
    (exactSectorMatchingToBipartite n Θ₁ Θ₂ M).1 b =
      (exactSectorCoordinateIndex n Θ₁ Θ₂).symm
        (M.mate (exactSectorCoordinateIndex n Θ₁ Θ₂ b,true)).1 := rfl

/-- Recover the existing honeycomb matching from its coordinate
permutation; the inverse permutation pairs the white triangles. -/
def exactSectorMatchingFromBipartite (n Θ₁ Θ₂ : ℕ+)
    (M : BipartitePerfectMatching (exactSectorBipartiteGraph n Θ₁ Θ₂)) :
    HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) where
  mate v := if v.2 then
    (exactSectorCoordinateIndex n Θ₁ Θ₂
      (M.1 ((exactSectorCoordinateIndex n Θ₁ Θ₂).symm v.1)),false)
    else (exactSectorCoordinateIndex n Θ₁ Θ₂
      (M.1.symm ((exactSectorCoordinateIndex n Θ₁ Θ₂).symm v.1)),true)
  adjacent v := by
    let e := exactSectorCoordinateIndex n Θ₁ Θ₂
    have forward (q : DiagonalTorus n Θ₁ Θ₂) :
        ∃ r : Fin 3, (e (M.1 (e.symm q)),false) =
          quotientNeighbor (diagonalLattice n Θ₁ Θ₂) (q,true) r := by
      obtain ⟨⟨b,r⟩,_,hr⟩ := Finset.mem_image.mp (M.2 (e.symm q))
      have hb : b = e.symm q := congrArg Prod.fst hr
      subst b
      refine ⟨r,Prod.ext ?_ (by simp [quotientNeighbor])⟩
      have hw := congrArg (fun p => e p.2) hr
      simpa [exactSectorEdgePair,e] using hw.symm
    rcases v with ⟨q,color⟩
    cases color with
    | true => exact forward q
    | false =>
      obtain ⟨r,hr⟩ := forward (e (M.1.symm (e.symm q)))
      have hr' : (q,false) = quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
          (e (M.1.symm (e.symm q)),true) r := by simpa using hr
      refine ⟨r,?_⟩
      change (e (M.1.symm (e.symm q)),true) =
        quotientNeighbor (diagonalLattice n Θ₁ Θ₂) (q,false) r
      rw [hr']
      exact (quotientNeighbor_involutive (diagonalLattice n Θ₁ Θ₂) r _).symm
  involutive v := by
    rcases v with ⟨q,color⟩
    cases color <;> simp

/-- Coordinate matchings and the original torus matchings are equivalent;
the signed-sum expansion therefore sums over exactly the source carrier. -/
def exactSectorMatchingEquiv (n Θ₁ Θ₂ : ℕ+) :
    HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) ≃
      BipartitePerfectMatching (exactSectorBipartiteGraph n Θ₁ Θ₂) where
  toFun := exactSectorMatchingToBipartite n Θ₁ Θ₂
  invFun := exactSectorMatchingFromBipartite n Θ₁ Θ₂
  left_inv M := by
    apply HoneycombTorusMatching.ext
    funext v
    rcases v with ⟨q,color⟩
    cases color
    · have hcolor : (M.mate (q,false)).2 = true := by
        rw [M.orientation_spec]; simp [quotientNeighbor]
      exact Prod.ext (by simp [exactSectorMatchingFromBipartite,
        exactSectorMatchingToBipartite, torusBlackToWhiteEquiv]) hcolor.symm
    · have hcolor : (M.mate (q,true)).2 = false := by
        rw [M.orientation_spec]; simp [quotientNeighbor]
      exact Prod.ext (by simp [exactSectorMatchingFromBipartite,
        exactSectorMatchingToBipartite, torusBlackToWhiteEquiv]) hcolor.symm
  right_inv M := by
    apply Subtype.ext
    apply Equiv.ext
    intro b
    simp [exactSectorMatchingToBipartite_apply,exactSectorMatchingFromBipartite]

end
end TiltedIsing.Impl.Lozenge
