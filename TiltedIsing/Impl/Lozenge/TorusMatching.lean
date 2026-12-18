-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.HoneycombTorusMatchingLift_of_injective
public import TiltedIsing.External.Defs.HoneycombTorusMatchingOrientation
public import TiltedIsing.External.Defs.PeriodicHoneycombMatching
public import TiltedIsing.External.Defs.PeriodicHoneycombMatchingMate

public import TiltedIsing.Impl.Lozenge.TorusGraph
public import TiltedIsing.Impl.Lozenge.TorusBounds

/-!
# Lifting perfect matchings through the honeycomb quotient

The local cover condition is proved for the physical periods, rather than
assumed in the physical matching equivalence. Periodicity is expressed as
constancy on translation classes of the triangle carrier.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- Compatibility lemma. -/
theorem HoneycombTorusMatching.orientation_spec {L : AddSubgroup HexCoord}
    (M : HoneycombTorusMatching L) (v : QuotientHexVertex L) :
    M.mate v = quotientNeighbor L v (M.orientation v) := (M.adjacent v).choose_spec

/-- Compatibility lemma. -/
theorem HoneycombTorusMatching.orientation_mate_of_injective {L : AddSubgroup HexCoord}
    (M : HoneycombTorusMatching L)
    (hL : ∀ v, Function.Injective (quotientNeighbor L v)) (v : QuotientHexVertex L) :
    M.orientation (M.mate v) = M.orientation v := by
  apply hL (M.mate v)
  rw [← M.orientation_spec, M.involutive, M.orientation_spec v]
  exact (quotientNeighbor_involutive L _ v).symm


/-- Orientation displacements remain distinct on the physical torus. -/
theorem quotientOffset_injective (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ)) :
    Function.Injective (fun i =>
      (QuotientAddGroup.mk (honeycombOffset i) : DiagonalTorus n Θ₁ Θ₂)) := by
  intro i j hij
  have hm : honeycombOffset i - honeycombOffset j ∈ diagonalLattice n Θ₁ Θ₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mp hij
  by_cases hz : honeycombOffset i - honeycombOffset j = 0
  · fin_cases i <;> fin_cases j <;> simp_all [honeycombOffset]
  · have hs := diagonalLattice_shortest n Θ₁ Θ₂ _ hm hz
    have hb : |(honeycombOffset i - honeycombOffset j).1| +
        |(honeycombOffset i - honeycombOffset j).2| ≤ 2 := by
      fin_cases i <;> fin_cases j <;> norm_num [honeycombOffset]
    omega

/-- The quotient map is injective on the three neighbours of every triangle. -/
theorem quotientNeighbor_injective (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    Function.Injective (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) v) := by
  intro i j hij
  have h := congrArg Prod.fst hij
  simp only [quotientNeighbor, add_right_inj] at h
  apply quotientOffset_injective n Θ₁ Θ₂ hn
  cases hv : v.2 <;> simpa [hv] using h

/-- The plane neighbour of index `i` is involutive. -/
theorem lozengeNeighbor_involutive (i : Fin 3) :
    Function.Involutive (fun v => lozengeNeighbor v i) := by
  rintro ⟨⟨x, y⟩, b⟩
  cases b <;> fin_cases i <;>
    simp [lozengeNeighbor, honeycombNeighborCoord, honeycombWhiteNeighborCoord,
      blackVertex, whiteVertex]

/-- Every triangle is paired with an adjacent triangle in the plane. -/
theorem PeriodicHoneycombMatching.adjacent {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (v : HexVertex) : honeycomb.Adj v (M.mate v) := by
  rcases v with ⟨p, b⟩
  cases b
  · exact (honeycomb_adj_white_iff p _).mpr ⟨_, rfl⟩
  · exact (honeycomb_adj_black_iff p _).mpr ⟨_, rfl⟩

/-- The periodic plane pairing is an involution, hence is a perfect matching. -/
theorem PeriodicHoneycombMatching.involutive {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) : Function.Involutive M.mate := by
  intro v
  change lozengeNeighbor (lozengeNeighbor v (M.val v))
    (M.val (lozengeNeighbor v (M.val v))) = v
  rw [M.property.2]
  exact lozengeNeighbor_involutive _ v

/-- A representative is used only to implement descent; invariance proves
independence from this choice. -/
noncomputable def quotientHexRepresentative (L : AddSubgroup HexCoord)
    (v : QuotientHexVertex L) : HexVertex := (quotientHex_surjective L v).choose

theorem quotientHexRepresentative_spec (L : AddSubgroup HexCoord)
    (v : QuotientHexVertex L) : quotientHex L (quotientHexRepresentative L v) = v :=
  (quotientHex_surjective L v).choose_spec

/-- Descend a periodic plane matching to the honeycomb quotient. -/
noncomputable def PeriodicHoneycombMatching.descend {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) : HoneycombTorusMatching L where
  mate v := quotientNeighbor L v (M.val (quotientHexRepresentative L v))
  adjacent v := ⟨_, rfl⟩
  involutive := by
    intro v
    let a := quotientHexRepresentative L v
    have ha : quotientHex L a = v := quotientHexRepresentative_spec L v
    have hb : quotientHex L (lozengeNeighbor a (M.val a)) =
        quotientNeighbor L v (M.val a) := by rw [← quotientNeighbor_mk, ha]
    have hc := M.property.1
      (quotientHexRepresentative L (quotientNeighbor L v (M.val a)))
      (lozengeNeighbor a (M.val a))
      ((quotientHexRepresentative_spec L _).trans hb.symm)
    change quotientNeighbor L (quotientNeighbor L v (M.val a))
      (M.val (quotientHexRepresentative L (quotientNeighbor L v (M.val a)))) = v
    rw [hc, M.property.2]
    exact quotientNeighbor_involutive L _ v

/-- Orientations are recovered uniquely when descending a periodic matching. -/
theorem PeriodicHoneycombMatching.descend_orientation_of_injective
    {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (hL : ∀ v, Function.Injective (quotientNeighbor L v)) (v : QuotientHexVertex L) :
    M.descend.orientation v = M.val (quotientHexRepresentative L v) := by
  apply hL v
  exact (M.descend.orientation_spec v).symm

/-- A matching is determined by its mate map. -/
theorem HoneycombTorusMatching.ext {L : AddSubgroup HexCoord}
    {M N : HoneycombTorusMatching L} (h : M.mate = N.mate) : M = N := by
  cases M
  cases N
  cases h
  rfl

/-- Recover the mate map of an arbitrary perfect subgraph of the quotient graph. -/
noncomputable def torusMatchingOfPerfectSubgraph {L : AddSubgroup HexCoord}
    (S : (quotientHoneycomb L).Subgraph) (hS : S.IsPerfectMatching) :
    HoneycombTorusMatching L where
  mate v := ((SimpleGraph.Subgraph.isPerfectMatching_iff.mp hS) v).choose
  adjacent v := S.adj_sub
    (((SimpleGraph.Subgraph.isPerfectMatching_iff.mp hS) v).choose_spec.1)
  involutive := by
    intro v
    let h := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hS
    exact ((h (h v).choose).choose_spec.2 v (h v).choose_spec.1.symm).symm

/-- The mate encoding covers exactly Mathlib's perfect subgraphs. -/
noncomputable def torusMatchingPerfectSubgraphEquiv (L : AddSubgroup HexCoord) :
    HoneycombTorusMatching L ≃
      {S : (quotientHoneycomb L).Subgraph // S.IsPerfectMatching} where
  toFun M := ⟨M.subgraph, M.isPerfectMatching⟩
  invFun S := torusMatchingOfPerfectSubgraph S.val S.property
  left_inv M := by
    apply HoneycombTorusMatching.ext
    funext v
    have h := ((SimpleGraph.Subgraph.isPerfectMatching_iff.mp M.isPerfectMatching) v).choose_spec.1
    change M.mate v = _ at h
    exact h.symm
  right_inv S := by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · change Set.univ = S.val.verts
      exact (SimpleGraph.Subgraph.isSpanning_iff.mp S.property.2).symm
    · funext v w
      apply propext
      change (((SimpleGraph.Subgraph.isPerfectMatching_iff.mp S.property) v).choose = w) ↔ _
      constructor
      · intro h
        rw [← h]
        exact ((SimpleGraph.Subgraph.isPerfectMatching_iff.mp S.property) v).choose_spec.1
      · intro h
        exact (((SimpleGraph.Subgraph.isPerfectMatching_iff.mp S.property) v).choose_spec.2 w h).symm

/-- A periodic plane matching is a perfect subgraph of the honeycomb. -/
def PeriodicHoneycombMatching.subgraph {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) : honeycomb.Subgraph where
  verts := Set.univ
  Adj v w := M.mate v = w
  adj_sub := by intro v w h; rw [← h]; exact M.adjacent v
  edge_vert := by simp
  symm := ⟨by intro v w h; rw [← h, M.involutive]⟩

theorem PeriodicHoneycombMatching.isPerfectMatching {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) : M.subgraph.IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  change ∃! w, M.mate v = w
  exact ⟨M.mate v, rfl, fun w hw => hw.symm⟩

/-- Perfect matchings of a locally injective honeycomb quotient are in bijection
with translation-periodic perfect matchings of the plane honeycomb. -/
noncomputable def matchingEquiv_of_injective (L : AddSubgroup HexCoord)
    (hL : ∀ v, Function.Injective (quotientNeighbor L v)) :
    HoneycombTorusMatching L ≃ PeriodicHoneycombMatching L where
  toFun M := M.lift_of_injective hL
  invFun M := M.descend
  left_inv M := by
    have hm : (M.lift_of_injective hL).descend.mate = M.mate := by
      funext v
      change quotientNeighbor L v
        (M.orientation (quotientHex L (quotientHexRepresentative L v))) = M.mate v
      rw [quotientHexRepresentative_spec, ← M.orientation_spec]
    exact HoneycombTorusMatching.ext hm
  right_inv M := by
    apply Subtype.ext
    funext v
    change M.descend.orientation (quotientHex L v) = M.val v
    rw [M.descend_orientation_of_injective hL]
    exact M.property.1 _ _ (quotientHexRepresentative_spec L _)

/-- The required physical-torus matching bijection, with no cover premise:
the numerical threshold is implied by the source's radius-five embedding regime. -/
noncomputable def honeycombTorusMatchingEquiv (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ)) :
    HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) ≃
      PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂) :=
  matchingEquiv_of_injective _ (quotientNeighbor_injective n Θ₁ Θ₂ hn)

end TiltedIsing.Impl.Lozenge

end
