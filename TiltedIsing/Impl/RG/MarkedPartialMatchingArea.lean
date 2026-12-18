-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ArbitraryMarkedEnvelope

/-! # Torus area comparisons for all connected partial matchings

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. These comparisons use partial matching and black
anchoring directly, without a containing physical-sector reference.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set MeasureTheory
noncomputable section
local instance partialAreaTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance partialAreaVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- A partial matching has at most one actual tile through each black
anchor. This uses no perfect matching extending the partial pattern. -/
theorem partialMatching_blackAnchor_injective {n Θ₁ Θ₂ : ℕ+}
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (hT : PeriodicBlackAnchored T)
    (hm : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ T))
    {q r : PeriodicTile n Θ₁ Θ₂} (hq : q ∈ T) (hr : r ∈ T) (ha : q.1 = r.1) : q = r := by
  apply periodicTileEdge_injective_black (hT q hq) (hT r hr)
  by_contra he
  have hq' : periodicTileEdge n Θ₁ Θ₂ q ∈ periodicTilePattern n Θ₁ Θ₂ T :=
    Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hr' : periodicTileEdge n Θ₁ Θ₂ r ∈ periodicTilePattern n Θ₁ Θ₂ T :=
    Finset.mem_image.mpr ⟨r,hr,rfl⟩
  have hd := hm.2 _ hq' _ hr' he
  have hmemq : q.1 ∈ (periodicTileEdge n Θ₁ Θ₂ q).toFinset := by
    simp [periodicTileEdge,Sym2.mem_toFinset,Sym2.mem_iff]
  have hmemr : q.1 ∈ (periodicTileEdge n Θ₁ Θ₂ r).toFinset := by
    rw [ha]
    simp [periodicTileEdge,Sym2.mem_toFinset,Sym2.mem_iff]
  exact Finset.disjoint_left.mp hd hmemq hmemr

/-- Uniform lower area bound for arbitrary physical partial matchings,
using disjoint black insets. -/
theorem partialMatching_card_le_flatTorusArea (n Θ₁ Θ₂ : ℕ+)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (hT : PeriodicBlackAnchored T)
    (hmatch : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ T)) :
    ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16) * T.card ≤
      flatTorusArea n Θ₁ Θ₂ (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ T)) := by
  classical
  let p := fun q : PeriodicTile n Θ₁ Θ₂ =>
    (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) q.1).1
  let F := fun q : PeriodicTile n Θ₁ Θ₂ => flatTorusProjection n Θ₁ Θ₂ '' blackInset (p q)
  have hblack (q : PeriodicTile n Θ₁ Θ₂) (hq : q ∈ T) : q.1.2 = true := hT q hq
  have hp (q : PeriodicTile n Θ₁ Θ₂) (hq : q ∈ T) :
      quotientHex (diagonalLattice n Θ₁ Θ₂) (blackVertex (p q)) = q.1 := by
    have hs := quotientHexRepresentative_spec (diagonalLattice n Θ₁ Θ₂) q.1
    apply Prod.ext
    · change (QuotientAddGroup.mk (p q) : DiagonalTorus n Θ₁ Θ₂) = q.1.1
      exact congrArg Prod.fst hs
    · exact (hblack q hq).symm
  have hdisj : (T : Set _).PairwiseDisjoint F := by
    intro q hq r hr hqr
    apply flatTorusProjection_blackInset_disjoint
    intro heq
    have hanchor : q.1 = r.1 := by
      rw [← hp q hq, ← hp r hr]
      exact Prod.ext heq rfl
    exact hqr (partialMatching_blackAnchor_injective T hT hmatch hq hr hanchor)
  calc
    _ = ∑ q ∈ T, flatTorusArea n Θ₁ Θ₂ (F q) := by
      simp only [F, flatTorusArea_blackInset, Finset.sum_const, nsmul_eq_mul]
      ring
    _ = flatTorusArea n Θ₁ Θ₂ (⋃ q ∈ T, F q) :=
      (flatTorusArea_biUnion_finset n Θ₁ Θ₂ T F hdisj
        (fun q hq => measurableSet_lift_projection_image n Θ₁ Θ₂
          (measurableSet_Icc.prod measurableSet_Icc))).symm
    _ ≤ _ := by
      apply flatTorusArea_mono
      intro x hx
      obtain ⟨q, hq, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
      apply Set.mem_iUnion₂.mpr
      refine ⟨blackVertex (p q), ?_, y, blackInset_subset (p q) hy, rfl⟩
      rw [hp q hq]
      exact (mem_periodicPatternSupport_iff n Θ₁ Θ₂ T _).mpr ⟨q, hq, Or.inl rfl⟩

/-- Exact covered-region identification needs only actual quotient edges,
not a containing reference or a perfect-matching extension. -/
theorem partialMatching_coveredRegion {n Θ₁ Θ₂ : ℕ+}
    (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (hm : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ T)) :
    torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ T : Set _) =
      periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ T) := by
  rw [torusCoveredRegion_eq_supportRegion n Θ₁ Θ₂ _ hm.1,periodicTilePattern_support]

/-- Uniform upper area bound on every finite physical tile pattern. -/
theorem partialPattern_area_le {n Θ₁ Θ₂ : ℕ+}
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    flatTorusArea n Θ₁ Θ₂ (periodicCoveredSupportRegion n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ T)) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) * (2 * T.card) := by
  apply (flatTorusArea_periodicCoveredSupportRegion_le n Θ₁ Θ₂ _).trans
  gcongr
  exact_mod_cast periodicPatternSupport_card_le T

end
end TiltedIsing.Impl.RG

