-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFootprintPiecesShift
public import TiltedIsing.Impl.Lozenge.GeometryStackReindex

/-!
# The enlarged-pattern containment test

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: complete local columns determine the good branch and
all long-row ball cores in the bad branch. Closure containment in a
common pattern is independent of the exterior reference tiling.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

theorem footprintStackPieces_range_eq_of_shifted_columns (φ ψ : Cube → Bool)
    (k : ℤ) (D : Finset Square)
    (heq : ∀ x ∈ footprintStackNeighborhood (diagonalShiftSupport k D),
      TiltedIsing.columnHeight ψ x = TiltedIsing.columnHeight φ (x + (k, k)) - k) :
    Set.range (footprintStackPieces ψ (diagonalShiftSupport k D)) =
      Set.range (footprintStackPieces φ D) := by
  ext p
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨footprintPiecesShiftEquiv k D i,
      (footprintStackPieces_eq_of_shifted_columns φ ψ k D heq i).symm.trans hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨(footprintPiecesShiftEquiv k D).symm i, ?_⟩
    rw [footprintStackPieces_eq_of_shifted_columns φ ψ k D heq,
      Equiv.apply_symm_apply, hi]

/-- Inside a common pattern, complete local columns determine the
actual enlargement, including its bad witness (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]).
This is a helper: the source node must discharge `heq` geometrically. -/
theorem enlargedPatternAtScales_eq_of_shifted_columns_of_subset
    (φ ψ : PlanarFootprintReference) (k : ℤ) (D : Finset Square)
    (P : Finset (HexVertex × HexVertex))
    (hPφ : (P : Set _) ⊆ φ.tiling) (hPψ : (P : Set _) ⊆ ψ.tiling)
    (heq : ∀ x ∈ footprintStackNeighborhood (diagonalShiftSupport k D),
      TiltedIsing.columnHeight ψ.spin x = TiltedIsing.columnHeight φ.spin (x + (k, k)) - k)
    (B L R : ℝ) (hR : 2 ≤ R)
    (hcl : enlargedPatternAtScales φ B L R hR D ⊆ P ∨
      enlargedPatternAtScales ψ B L R hR (diagonalShiftSupport k D) ⊆ P) :
    enlargedPatternAtScales ψ B L R hR (diagonalShiftSupport k D) =
      enlargedPatternAtScales φ B L R hR D := by
  have hT := footprintStackPattern_eq_of_shifted_columns φ.spin ψ.spin k D heq
  have hp := footprintStackPieces_range_eq_of_shifted_columns φ.spin ψ.spin k D heq
  have hw :
      (footprintStackWitness ψ.spin ψ.monotone ψ.ends (diagonalShiftSupport k D) L R hR : Set _) =
        stackEnlargement ψ.tiling (footprintStackPattern φ.spin D)
          (footprintStackPieces φ.spin D) L R := by
    rw [footprintStackWitness_coe, hT]
    exact stackEnlargement_eq_of_range_eq ψ.tiling _ _ _ hp L R
  unfold enlargedPatternAtScales at hcl ⊢
  rw [hT, diagonalShiftSupport_card] at hcl ⊢
  split_ifs at hcl ⊢ with hg
  · rfl
  · apply Finset.coe_injective
    rw [hw, footprintStackWitness_coe]
    rcases hcl with hcl | hcl
    · exact stackEnlargement_ambient_eq_of_subset φ.tiling ψ.tiling
        φ.isPerfectMatching ψ.isPerfectMatching P _ hPφ hPψ _ L R
        (by
          intro e he
          apply hcl
          rw [← Finset.mem_coe, footprintStackWitness_coe]
          exact he)
    · apply Eq.symm
      exact stackEnlargement_ambient_eq_of_subset ψ.tiling φ.tiling
        ψ.isPerfectMatching φ.isPerfectMatching P _ hPψ hPφ _ L R
        (by
          intro e he
          apply hcl
          rw [← Finset.mem_coe, hw]
          exact he)

/-- The candidate containment decision agrees in either reference,
without assuming in advance that the enlargement fits in P. -/
theorem enlargedPatternAtScales_subset_iff_of_shifted_columns
    (φ ψ : PlanarFootprintReference) (k : ℤ) (D : Finset Square)
    (P : Finset (HexVertex × HexVertex))
    (hPφ : (P : Set _) ⊆ φ.tiling) (hPψ : (P : Set _) ⊆ ψ.tiling)
    (heq : ∀ x ∈ footprintStackNeighborhood (diagonalShiftSupport k D),
      TiltedIsing.columnHeight ψ.spin x = TiltedIsing.columnHeight φ.spin (x + (k, k)) - k)
    (B L R : ℝ) (hR : 2 ≤ R) :
    enlargedPatternAtScales ψ B L R hR (diagonalShiftSupport k D) ⊆ P ↔
      enlargedPatternAtScales φ B L R hR D ⊆ P := by
  constructor
  · intro h
    rwa [← enlargedPatternAtScales_eq_of_shifted_columns_of_subset φ ψ k D P hPφ hPψ
      heq B L R hR (Or.inr h)]
  · intro h
    rwa [enlargedPatternAtScales_eq_of_shifted_columns_of_subset φ ψ k D P hPφ hPψ
      heq B L R hR (Or.inl h)]

end
end TiltedIsing.Impl.Lozenge
