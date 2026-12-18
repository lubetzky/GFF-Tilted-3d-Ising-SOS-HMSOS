-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalCoefficients
public import TiltedIsing.Impl.Lozenge.TorusGraph
public import TiltedIsing.External.Defs.HoneycombTorusMatchingOrientation

/-! # Canonical matching weight on every torus tiling

The disjoint connected-pattern sum in §4.1.1 [`sec:canonical-extension`]. It is formed from
the existing honeycomb matching, its orientation-labelled tiles, and the
canonical coefficient triple; no physical-sector extension is required
of the matching supplied to this definition.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable
local instance canonicalCompletionTileDecidableEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance canonicalCompletionVerticesFintype (n Θ₁ Θ₂ : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

/-- Read a torus matching as the existing black-triangle/orientation
tile codes, §4.1.1 [`sec:canonical-extension`]. -/
def canonicalMatchingTiles {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Finset (PeriodicTile n Θ₁ Θ₂) :=
  (Finset.univ.filter (fun v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) => v.2)).image
    (fun v => (v, M.orientation v))

/-- Connected subpatterns of a fixed matching, §4.1.1 [`sec:canonical-extension`].
Connectedness is in the induced graph on the pattern's own triangles. -/
def canonicalCompletionPatterns {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Finset (Finset (PeriodicTile n Θ₁ Θ₂)) :=
  (canonicalMatchingTiles M).powerset.filter (fun P =>
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)

/-- Collections of connected patterns contained in the matching whose
triangle supports are pairwise disjoint, §4.1.1 [`sec:canonical-extension`]. -/
def canonicalCompletionCollections {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Finset (Finset (Finset (PeriodicTile n Θ₁ Θ₂))) :=
  (canonicalCompletionPatterns M).powerset.filter (fun F =>
    (F : Set _).Pairwise (fun P Q => Disjoint
      (periodicPatternSupport n Θ₁ Θ₂ P) (periodicPatternSupport n Θ₁ Θ₂ Q)))

/-- eq. (4.1) [`eq:rg-pattern-completion`]: the finite disjoint-pattern sum over every
torus matching, using the full canonical coefficient, §4.1.1 [`sec:canonical-extension`]. -/
def canonicalCompletion (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : ENNReal :=
  ∑ F ∈ canonicalCompletionCollections M,
    ∏ P ∈ F, (canonicalCoefficients K hK β hR P).1

/-- The empty collection contributes exactly one to the canonical
matching sum, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCompletion_one_le (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    1 ≤ canonicalCompletion K hK β hR M := by
  have he : (∅ : Finset (Finset (PeriodicTile n Θ₁ Θ₂))) ∈
      canonicalCompletionCollections M := by
    simp [canonicalCompletionCollections]
  have hh := Finset.single_le_sum (fun F (_ : F ∈ canonicalCompletionCollections M) =>
    show (0 : ENNReal) ≤ ∏ P ∈ F, (canonicalCoefficients K hK β hR P).1 from bot_le) he
  simpa [canonicalCompletion] using hh

/-- Positivity of the canonical completion does not require that the
torus matching lie in the prescribed physical sector, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCompletion_pos (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    0 < canonicalCompletion K hK β hR M :=
  lt_of_lt_of_le (by norm_num) (canonicalCompletion_one_le K hK β hR M)

end
end TiltedIsing.Impl.RG
