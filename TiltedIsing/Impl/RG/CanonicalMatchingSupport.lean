-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPhysicalMatching

/-! # Disjoint tiles and disjoint triangle supports in one torus matching

§4.1.1 [`sec:canonical-extension`]. Sharing a triangle in a matching means
sharing its unique tile. Geometric boundary contacts remain permitted.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge Set
noncomputable section
local instance matchingSupportVertexFintype (n Θ₁ Θ₂ : ℕ+) : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _
local instance matchingSupportTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A matching's tile codes retain the black triangle and its selected
orientation, without multiplicities. -/
theorem canonicalMatchingTiles_spec {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (p : PeriodicTile n Θ₁ Θ₂) (hp : p ∈ canonicalMatchingTiles M) :
    p.1.2 = true ∧ p.2 = M.orientation p.1 := by
  classical
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨(Finset.mem_filter.mp hv).2,rfl⟩

/-- Two tiles of one matching sharing a triangle are equal. -/
theorem canonicalMatchingTiles_eq_of_commonTriangle {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (p q : PeriodicTile n Θ₁ Θ₂) (hp : p ∈ canonicalMatchingTiles M)
    (hq : q ∈ canonicalMatchingTiles M)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hvp : v = p.1 ∨ v = quotientNeighbor _ p.1 p.2)
    (hvq : v = q.1 ∨ v = quotientNeighbor _ q.1 q.2) : p = q := by
  obtain ⟨hpb,hpo⟩ := canonicalMatchingTiles_spec M p hp
  obtain ⟨hqb,hqo⟩ := canonicalMatchingTiles_spec M q hq
  have hpw : (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) p.1 p.2).2 = false := by
    simp [quotientNeighbor,hpb]
  have hqw : (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q.1 q.2).2 = false := by
    simp [quotientNeighbor,hqb]
  have hfirst : p.1 = q.1 := by
    rcases hvp with h | h <;> rcases hvq with k | k
    · exact h.symm.trans k
    · have hh := congrArg Prod.snd (h.symm.trans k)
      simp only [hpb,hqw] at hh
      cases hh
    · have hh := congrArg Prod.snd (h.symm.trans k)
      simp only [hpw,hqb] at hh
      cases hh
    · have hh := h.symm.trans k
      rw [hpo,hqo,← M.orientation_spec,← M.orientation_spec] at hh
      exact M.involutive.injective hh
  exact Prod.ext hfirst (hpo.trans ((congrArg M.orientation hfirst).trans hqo.symm))

/-- Tile disjointness and source triangle-support disjointness coincide
inside any fixed torus matching, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalMatchingTiles_supportDisjoint_iff {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P Q : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : P ⊆ canonicalMatchingTiles M) (hQ : Q ⊆ canonicalMatchingTiles M) :
    Disjoint (periodicPatternSupport n Θ₁ Θ₂ P) (periodicPatternSupport n Θ₁ Θ₂ Q) ↔
      Disjoint P Q := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro e heP heQ
    exact Finset.disjoint_left.mp h
      ((mem_periodicPatternSupport_iff n Θ₁ Θ₂ _ _).mpr ⟨e,heP,Or.inl rfl⟩)
      ((mem_periodicPatternSupport_iff n Θ₁ Θ₂ _ _).mpr ⟨e,heQ,Or.inl rfl⟩)
  · intro h
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    obtain ⟨p,hp,hvp⟩ := (mem_periodicPatternSupport_iff n Θ₁ Θ₂ _ _).mp hvP
    obtain ⟨q,hq,hvq⟩ := (mem_periodicPatternSupport_iff n Θ₁ Θ₂ _ _).mp hvQ
    have he := canonicalMatchingTiles_eq_of_commonTriangle M p q (hP hp) (hQ hq) v hvp hvq
    exact Finset.disjoint_left.mp h hp (he.symm ▸ hq)

/-- Every actual physical reference tile occurs in its descended matching;
this is the reverse of `canonicalMatchingTiles_subset_reference`. -/
theorem referenceTiles_subset_canonicalMatching {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin ⊆
      (canonicalMatchingTiles φ.matching.descend : Set _) := by
  classical
  rintro p ⟨e,he,rfl⟩
  have heb : e.1.2 = true := by
    obtain ⟨⟨⟨c,i⟩,hc⟩,rfl⟩ := he
    change (plaquetteEdge c i).1.2 = true
    fin_cases i <;> rfl
  have hp : (projectPeriodicTile n Θ₁ Θ₂ e).1 =
      quotientHex (diagonalLattice n Θ₁ Θ₂) e.1 := by simp [projectPeriodicTile,heb]
  have ho : (projectPeriodicTile n Θ₁ Θ₂ e).2 =
      φ.matching.descend.orientation (projectPeriodicTile n Θ₁ Θ₂ e).1 := by
    rw [φ.matching.descend_orientation_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)]
    have hh := φ.matching.property.1
      (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) (projectPeriodicTile n Θ₁ Θ₂ e).1)
      e.1 ((quotientHexRepresentative_spec _ _).trans hp)
    exact (φ.matching_agreement e he).symm.trans hh.symm
  apply Finset.mem_image.mpr
  refine ⟨(projectPeriodicTile n Θ₁ Θ₂ e).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · rw [hp]
    exact heb
  · exact Prod.ext rfl ho.symm

end
end TiltedIsing.Impl.RG
