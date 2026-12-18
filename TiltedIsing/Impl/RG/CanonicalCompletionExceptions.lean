-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalCompletion

/-! # Size of exceptional canonical patterns

§4.1.1 [`sec:canonical-extension`]. A connected torus pattern whose
covered region fails the small-diameter test has linearly many tiles.
Paths are taken in the induced graph on its own triangle support.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalCompletionExceptionsTileDecidableEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A tile contributes at most two triangles, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalPattern_support_card_le {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (periodicPatternSupport n Θ₁ Θ₂ P).card ≤ 2 * P.card := by
  classical
  unfold periodicPatternSupport
  calc
    _ ≤ ∑ t ∈ P, ({t.1, quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2} : Finset _).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ P, 2 := by
      apply Finset.sum_le_sum
      intro t ht
      exact (Finset.card_insert_le _ _).trans (by simp)
    _ = 2 * P.card := by simp [mul_comm]

/-- Tile codes describe actual honeycomb edges, so their covered region
is exactly the union of the triangles in their support, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalPattern_coveredRegion {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _) =
      periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ P) := by
  classical
  letI : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _
  rw [torusCoveredRegion_eq_supportRegion, periodicTilePattern_support]
  intro e he
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
  change (honeycombTorus n Θ₁ Θ₂).Adj t.1
    (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2)
  exact ⟨t.2,rfl⟩

/-- A connected pattern has diameter at most six times its tile count,
§4.1.1 [`sec:canonical-extension`]. The bound uses paths entirely inside its triangle support. -/
theorem canonicalPattern_diameter_le_six_card {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _))
      (6 * P.card) := by
  have hP : 1 ≤ P.card := by
    by_contra hn
    have he : P = ∅ := Finset.card_eq_zero.mp (by omega)
    subst P
    obtain ⟨v⟩ := hc.nonempty
    simpa [periodicPatternSupport] using v.2
  have hPr : (1 : ℝ) ≤ P.card := by exact_mod_cast hP
  have hs : ((periodicPatternSupport n Θ₁ Θ₂ P).card : ℝ) ≤ 2 * P.card := by
    exact_mod_cast canonicalPattern_support_card_le P
  intro x hx y hy
  rw [canonicalPattern_coveredRegion] at hx hy
  have hd := quotientAnchorRegion_pair_dist_le (periodicPatternSupport n Θ₁ Θ₂ P) hc
    (periodicCoveredSupportRegion_subset_anchorRegion n Θ₁ Θ₂ _ hx)
    (periodicCoveredSupportRegion_subset_anchorRegion n Θ₁ Θ₂ _ hy)
  have hb : x ∈ flatTorusBall n Θ₁ Θ₂ y (6 * P.card) := by
    rw [flatTorusBall_eq_dist]
    change flatTorusDist n Θ₁ Θ₂ x y < 6 * P.card
    linarith
  obtain ⟨u,v,hu,hv,hd⟩ := hb
  exact ⟨u,v,hu,hv,hd.le⟩

/-- Every nonsmall connected canonical pattern has at least `c_* n`
lozenges with a positive constant depending only on the slope set,
§4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCompletion_exception_size
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
      (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      ¬ IsSmallCanonicalPattern K hK P → c * (n : ℕ) ≤ P.card := by
  refine ⟨periodicLocalityCutoff K hK / 6,
    div_pos (periodicLocalityCutoff_pos K hK) (by norm_num), ?_⟩
  intro n Θ₁ Θ₂ P hc hn
  have hd := canonicalPattern_diameter_le_six_card P hc
  have hh : periodicLocalityCutoff K hK * (n : ℕ) < 6 * P.card := by
    by_contra hh
    apply hn
    intro x hx y hy
    obtain ⟨u,v,hu,hv,hd⟩ := hd x hx y hy
    exact ⟨u,v,hu,hv,hd.trans (le_of_not_gt hh)⟩
  linarith

end
end TiltedIsing.Impl.RG
