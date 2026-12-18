-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgInputThinCount

/-! # Covariance on generic RG edge-orbit patterns

§6.2.3 [`sec:hmsos-rooting`]. The intrinsic quotient translation and the physical
translation act on exactly the same black endpoints and direction labels.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical
local instance hmsosRgCovarianceTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance hmsosRgCovarianceVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Changing the presentation of the period subgroup commutes with translation. -/
theorem rgQuotientVertexEquiv_translation {L L' : AddSubgroup HexCoord}
    (h : L = L') (t : HexCoord) (v : QuotientHexVertex L) :
    rgQuotientVertexEquiv h (rgTranslateTorusVertex L (QuotientAddGroup.mk t) v) =
      rgTranslateTorusVertex L' (QuotientAddGroup.mk t) (rgQuotientVertexEquiv h v) := by
  cases h
  rfl

/-- The physical inverse carrier map commutes with a generic RG translation. -/
theorem hmsosRgPattern_translation (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P Q : RGTorusPattern T) (h : rgTorusTranslationRelated T P Q) :
    ∃ t : HexCoord, hmsosRgPattern T n Θ₁ Θ₂ hL Q.1 =
      canonicalPatternTranslation t (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective d
  let u : HexCoord := (t.2-t.1,-t.1)
  have hu : sortingTranslation u = t := by ext <;> simp [u,sortingTranslation]
  refine ⟨u,?_⟩
  unfold hmsosRgPattern
  rw [hd]
  simp only [Finset.image_image]
  rw [canonicalPatternTranslation,Equiv.finsetCongr_apply,Finset.map_eq_image,
    Finset.image_image]
  apply Finset.image_congr
  intro e he
  apply Prod.ext
  · change rgQuotientVertexEquiv hL
        (rgTranslateTorusVertex _ (QuotientAddGroup.mk t) e.1.1) =
      canonicalVertexTranslation n Θ₁ Θ₂ u (rgQuotientVertexEquiv hL e.1.1)
    simpa [rgTranslateTorusVertex,canonicalVertexTranslation,hu,add_comm] using
      rgQuotientVertexEquiv_translation hL t e.1.1
  · rfl

/-- All three actual canonical coefficient parts are covariant on the
RG carrier; the temperature threshold is unnecessary for this identity. -/
theorem hmsosRgCoefficientParts_translation
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hn : 1000 ≤ (n : ℕ))
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P Q : RGTorusPattern T) (h : rgTorusTranslationRelated T P Q) :
    hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P =
      hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL Q := by
  obtain ⟨t,ht⟩ := hmsosRgPattern_translation T n Θ₁ Θ₂ hL P Q h
  unfold hmsosRgCoefficientParts
  rw [ht]
  exact (canonicalCoefficients_translation K hK hn β hR _ t
    (hmsosRgPattern_connected T n Θ₁ Θ₂ hL P)).symm

/-- Real coefficient parts for the generic RG interface. Their finiteness
is proved before using their sums or their envelope bounds. -/
def hmsosRgRealParts (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T) :
    ℝ × ℝ × ℝ :=
  let a := hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P
  (a.1.toReal,a.2.1.toReal,a.2.2.toReal)

/-- The empty family contributes one, so nonnegative canonical coefficients
give a positive completion on every RG perfect edge matching. -/
theorem hmsosRgCompletion_one_le
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RGTorusPerfectEdgeMatching T) :
    1 ≤ rgTorusPatternCompletion
      (fun P => (hmsosRgRealParts K hK β hR T n Θ₁ Θ₂ hL P).1) M.1 := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  have he : (∅ : Finset (RGTorusPattern T)) ∈
      (Finset.univ : Finset (Finset (RGTorusPattern T))).filter (IsAllowedRGFamily M.1) := by
    simp [IsAllowedRGFamily]
  have h := Finset.single_le_sum (f := fun C : Finset (RGTorusPattern T) =>
      ∏ P ∈ C, (hmsosRgRealParts K hK β hR T n Θ₁ Θ₂ hL P).1)
    (fun C _ => Finset.prod_nonneg (fun P _ => ENNReal.toReal_nonneg)) he
  simpa only [Finset.prod_empty,rgTorusPatternCompletion] using h

end
end TiltedIsing.Impl.RG
