-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgCovariance

/-! # Rooted canonical fat count on RG edge-orbit patterns

§4 [`sec:model-grassmann`]. The black-anchored physical decoder is injective on
physical diagonal tori, so no labelled patterns are lost in the count.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical
local instance hmsosRgFatCountVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance hmsosRgFatCountTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Counting generic fat patterns is bounded by the physical
canonical rooted family, with no reference or lift multiplicity. -/
theorem hmsosRgFatRootedCount_le
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) :
    (rgTorusRootedPatterns T root s (fun P =>
      (hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P).2.2 ≠ 0)).ncard ≤
      (rootedCanonicalFatPatterns K hK β hR n Θ₁ Θ₂ (rgQuotientVertexEquiv hL root) s).ncard := by
  apply Set.ncard_le_ncard_of_injOn
    (fun P : RGTorusPattern T => periodicTilePattern n Θ₁ Θ₂
      (hmsosRgPattern T n Θ₁ Θ₂ hL P.1))
  · rintro P ⟨hs,hf,hr⟩
    refine ⟨hmsosRgPattern T n Θ₁ Θ₂ hL P.1,
      (hmsosRgPattern_card T n Θ₁ Θ₂ hL _).trans hs,rfl,?_,
      hmsosRgPattern_connected T n Θ₁ Θ₂ hL P,hf⟩
    rw [hmsosRgPattern_support]
    exact Finset.mem_image.mpr ⟨root,hr,rfl⟩
  · intro P hP Q hQ he
    apply Subtype.ext
    apply hmsosRgPattern_injective T n Θ₁ Θ₂ hL
    exact periodicTilePattern_injective_black
      (hmsosRgPattern_black T n Θ₁ Θ₂ hL P.1)
      (hmsosRgPattern_black T n Θ₁ Θ₂ hL Q.1) he

end
end TiltedIsing.Impl.RG
