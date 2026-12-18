-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFatness

/-! # Fatness of an arbitrary periodic six-class presentation

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Recover physical tiles in the
presentation's own reference tiling, so the remainder area estimate
applies without requiring any additional presentation data.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
attribute [local instance] Classical.propDecidable
local instance periodicPresentationFatTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Lift a presentation edge using its own reference-tiling witness. -/
def PeriodicSixUnionPresentation.liftTile
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) (e : ↥p.tiles) :
    PeriodicTile n Θ₁ Θ₂ :=
  projectPeriodicTile n Θ₁ Θ₂ (p.subset_tiling e.val e.property).choose

/-- The lift belongs to the same physical reference tiling. -/
theorem PeriodicSixUnionPresentation.liftTile_mem
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) (e : ↥p.tiles) :
    p.liftTile e ∈ projectPeriodicTile n Θ₁ Θ₂ '' p.tiling :=
  ⟨_,(p.subset_tiling e.val e.property).choose_spec.1,rfl⟩

/-- Lifting and then forgetting the direction label returns the edge. -/
theorem PeriodicSixUnionPresentation.liftTile_edge
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) (e : ↥p.tiles) :
    periodicTileEdge n Θ₁ Θ₂ (p.liftTile e) = e.val := by
  have ha := (p.subset_tiling e.val e.property).choose_spec
  exact (periodicTileEdge_project n Θ₁ Θ₂ _ (p.perfect.1 _ ha.1)).trans ha.2

/-- Recover a physical subpattern on the existing direction-labelled carrier. -/
def PeriodicSixUnionPresentation.physicalSubpattern
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (S : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :
    Finset (PeriodicTile n Θ₁ Θ₂) :=
  (p.tiles.attach.filter fun e => e.val ∈ S).image p.liftTile

/-- The recovered subpattern stays in the reference tiling. -/
theorem PeriodicSixUnionPresentation.physicalSubpattern_subset_tiling
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (S : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :
    (p.physicalSubpattern S : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' p.tiling := by
  intro q hq
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hq
  exact p.liftTile_mem e

/-- Recovering a subpattern does not lose or create lozenges. -/
theorem PeriodicSixUnionPresentation.physicalSubpattern_pattern
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (S : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) (hS : S ⊆ p.tiles) :
    periodicTilePattern n Θ₁ Θ₂ (p.physicalSubpattern S) = S := by
  ext e
  simp only [periodicTilePattern, physicalSubpattern, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q,⟨t,⟨_,ht⟩,rfl⟩,he⟩
    rw [p.liftTile_edge] at he
    exact he ▸ ht
  · intro he
    let t : ↥p.tiles := ⟨e,hS he⟩
    exact ⟨p.liftTile t,⟨t,⟨Finset.mem_attach _ _,he⟩,rfl⟩,p.liftTile_edge t⟩

/-- Recovering physical tiles preserves cardinality. -/
theorem PeriodicSixUnionPresentation.physicalSubpattern_card
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (S : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) (hS : S ⊆ p.tiles) :
    (p.physicalSubpattern S).card = S.card := by
  have hh := periodicTilePattern_card n Θ₁ Θ₂ p.tiling p.perfect p.periodic p.agreement
    (p.physicalSubpattern S) (p.physicalSubpattern_subset_tiling S)
  rw [p.physicalSubpattern_pattern S hS] at hh
  exact hh.symm

/-- The remainder is part of the underlying union. -/
theorem PeriodicSixUnionPresentation.remainder_subset
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) : p.remainder ⊆ p.tiles := by
  rw [p.union_eq]
  exact Finset.subset_union_right

/-- The physical remainder inherits the exact presentation budget. -/
theorem PeriodicSixUnionPresentation.physicalSubpattern_remainder_le
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    ((p.physicalSubpattern p.remainder).card : ℝ) ≤ δ * (p.physicalSubpattern p.tiles).card := by
  rw [p.physicalSubpattern_card _ p.remainder_subset,
    p.physicalSubpattern_card _ (Finset.Subset.refl _),p.size_eq]
  exact p.remainder_le

/-- The recovered physical tiles have precisely the original core decomposition. -/
theorem PeriodicSixUnionPresentation.physicalSupport_ballClosure_remainder
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    periodicPatternSupport n Θ₁ Θ₂ (p.physicalSubpattern p.tiles) =
      quotientTilingClosureSupport n Θ₁ Θ₂ p.tiling
        (flatTorusBallUnion n Θ₁ Θ₂ (Finset.univ.biUnion p.centers : Set _) R) ∪
      periodicPatternSupport n Θ₁ Θ₂ (p.physicalSubpattern p.remainder) := by
  rw [← periodicTilePattern_support n Θ₁ Θ₂ (p.physicalSubpattern p.tiles),
    ← periodicTilePattern_support n Θ₁ Θ₂ (p.physicalSubpattern p.remainder),
    p.physicalSubpattern_pattern _ (Finset.Subset.refl _),
    p.physicalSubpattern_pattern _ p.remainder_subset]
  apply Finset.ext
  intro v
  have hh := congrArg (fun V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) => v ∈ V)
    p.support_ballClosure_remainder
  simpa only [Finset.mem_union,Finset.coe_biUnion,Finset.coe_univ,Set.mem_univ,Set.iUnion_true] using
    iff_of_eq hh

/-- The geometric error depends on the remainder fraction and radius,
with no radius-to-systole or contractibility hypothesis. -/
theorem PeriodicSixUnionPresentation.isFatTorus
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (hR : 2 ≤ R) (hδ : 0 ≤ δ) :
    IsFatTorusPattern n Θ₁ Θ₂ (p.tiles : Set _)
      ⟨70 / R + 32 * δ, by
        have hRp : 0 < R := by linarith
        positivity⟩
      ⟨R / 2, by linarith⟩ := by
  have hfat := isFatTorus_of_ballClosure_remainder n Θ₁ Θ₂ p.tiling p.perfect p.periodic p.agreement
    (p.physicalSubpattern p.tiles) (p.physicalSubpattern p.remainder)
    (Finset.univ.biUnion p.centers) hR hδ
    (p.physicalSubpattern_subset_tiling p.tiles) (p.physicalSubpattern_subset_tiling p.remainder)
    (by
      convert p.physicalSupport_ballClosure_remainder using 1 <;>
        ext v <;> simp only [Finset.mem_union]) p.physicalSubpattern_remainder_le
  unfold IsFatTorusPattern
  rw [← p.physicalSubpattern_pattern p.tiles (Finset.Subset.refl _),
    periodicTilePattern_coveredRegion n Θ₁ Θ₂ p.tiling p.perfect p.periodic p.agreement
      (p.physicalSubpattern p.tiles) (p.physicalSubpattern_subset_tiling p.tiles)]
  exact hfat

end
end TiltedIsing.Impl.Lozenge
