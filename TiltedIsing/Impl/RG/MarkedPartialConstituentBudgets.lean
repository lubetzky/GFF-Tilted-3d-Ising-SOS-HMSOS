-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialPresentation

/-! # Net budgets in each constituent's own reference

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Each source six-class presentation supplies its own
occupied-cell and fine-triangle budgets. These estimates can be summed
before merging references, so the merged partial matching needs no extension.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Set
noncomputable section
open scoped Classical

/-- The original presentation's triangle counts, without assumptions on
any other constituent's containing tiling. -/
theorem constituentPresentation_triangle_budgets {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    (∀ i, ((TorusPatterns.lozengePatternSupport (p.classes i)).card : ℝ) ≤ 2*s) ∧
    ((TorusPatterns.lozengePatternSupport p.remainder).card : ℝ) ≤ 2*δ*s := by
  constructor
  · intro i
    rw [TorusPatterns.lozengePatternSupport_card _
      (periodicLozengeMatching_mono (p.subsets.1 i) p.matching)]
    have h := Finset.card_le_card (p.subsets.1 i)
    rw [p.size_eq] at h
    exact_mod_cast Nat.mul_le_mul_left 2 h
  · rw [TorusPatterns.lozengePatternSupport_card _
      (periodicLozengeMatching_mono p.subsets.2 p.matching)]
    push_cast
    linarith [p.remainder_le]

/-- Occupied-cell area budget for one constituent, in its own reference. -/
theorem constituentPresentation_occupied_budget {n Θ₁ Θ₂ : ℕ+} {l R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ*l^2 ≤ 1) :
    l^2 * ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
      (TorusPatterns.lozengePatternSupport p.tiles))).card : ℝ) ≤ 2000*s := by
  obtain ⟨hsize,hrem⟩ := constituentPresentation_triangle_budgets p
  have hc := N.sixClassCells_bound_of_triangle_budgets hl hsys hR hδ hδl
    (Nat.cast_nonneg s) p.tiling p.perfect p.centers
    (fun i => TorusPatterns.lozengePatternSupport (p.classes i))
    (TorusPatterns.lozengePatternSupport p.remainder) p.closure_eq hsize hrem
  rw [N.sixClassCells_eq_unionRegion,← periodicSixUnionSupports_union,
    ← p.union_eq] at hc
  exact hc

/-- Fine-triangle budget for the same constituent and its six true core
closures, with no common tiling imposed on the eventual output. -/
theorem constituentPresentation_fine_budget {n Θ₁ Θ₂ : ℕ+} {l R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R) (hδ : 0 ≤ δ) :
    ((N.sixClassFineTriangles
      (fun i => TorusPatterns.lozengePatternSupport (p.classes i))
      (TorusPatterns.lozengePatternSupport p.remainder)).card : ℝ) ≤
        3000000*(l/R+δ*l^2)*s := by
  obtain ⟨hsize,hrem⟩ := constituentPresentation_triangle_budgets p
  exact N.sixClassFineTriangles_bound_of_triangle_budgets hl hsys hR hδ
    (Nat.cast_nonneg s) p.tiling p.perfect p.centers
    (fun i => TorusPatterns.lozengePatternSupport (p.classes i))
    (TorusPatterns.lozengePatternSupport p.remainder) p.closure_eq hsize hrem

end
end TiltedIsing.Impl.RG

