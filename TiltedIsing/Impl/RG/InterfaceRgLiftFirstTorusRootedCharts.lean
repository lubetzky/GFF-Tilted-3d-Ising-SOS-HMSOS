-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstCommonBulk
import TiltedIsing.Impl.RG.BulkFirstStepTranslationCarrier

/-! # A fixed planar root for small lift-first torus patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem member_image_with_eq {α γ : Type*} (d : DecidableEq γ)
    (f : α → γ) (S : Finset α) (x : γ) :
    x ∈ @Finset.image _ _ d f S ↔ ∃ y ∈ S, f y = x :=
  @Finset.mem_image α γ d f S x

/-- Reanchor a small-pattern lift at any chosen representative of its
quotient root. Translation leaves the tile projection and edge count exact. -/
theorem interfaceRgLiftFirstGeometricLift_reanchor
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (P : RGTorusPattern T) (hs : IsSmallCanonicalPattern K hK (hmsosRgPattern T n a b hΛ P.val))
    {root : QuotientHexVertex (rgPeriodLattice T.basis)} (hroot : root ∈ rgTorusPatternSupport P)
    (z : HexVertex) (hz : quotientHex (diagonalLattice n a b) z = rgQuotientVertexEquiv hΛ root) :
    let A := interfaceRgLiftFirstGeometricLift K hK hn T hΛ P hs
    ∃ B : RGPlanarPattern, z ∈ rgPlanarPatternSupport B.val ∧
      rgPlanarTranslationRelated A B ∧ rgPlanarPatternSize B = rgTorusPatternSize P ∧
      (hmsosRgPlanarEdges B).image (projectPeriodicTile n a b) = hmsosRgPattern T n a b hΛ P.val := by
  intro A
  let W := hmsosRgPattern T n a b hΛ P.val
  let D := periodicLocalityCutoff K hK * (n : ℕ)
  have hb := hmsosRgPattern_black T n a b hΛ P.val
  let c := liftFirst_exists_liftCenter W hb (hmsosRgPattern_connected T n a b hΛ P)
  let F := hmsosRgPlanarEdges A
  have hF : F = rgGeometricLift W c.choose (D + 1) := hmsosRgPatternOfEdges_edges _ _ _ _ _
  have himage (d : DecidableEq (PeriodicTile n a b)) :
      @Finset.image _ _ d (projectPeriodicTile n a b) F = W := by
    rw [hF]
    convert rgGeometricLift_image W hb c.choose D hs c.choose_spec using 1
    ext q
    simp only [Finset.mem_image]
  have hp := periodicPatternSupport_project n a b F
    (fun e he => A.val.2.1 e (A.2.1.mem_toFinset.mp he))
  rw [himage _] at hp
  have hroot' : quotientHex (diagonalLattice n a b) z ∈ periodicPatternSupport n a b W := by
    change _ ∈ periodicPatternSupport n a b (hmsosRgPattern T n a b hΛ P.val)
    rw [hmsosRgPattern_support, hz, member_image_with_eq]
    exact ⟨root, hroot, rfl⟩
  rw [hp, member_image_with_eq] at hroot'
  obtain ⟨x, hx, hq⟩ := hroot'
  let d := z.1 - x.1
  have hd : d ∈ diagonalLattice n a b := ((quotientHex_eq_iff _ _ _).mp hq.symm).1
  have hzx : translateHex d x = z := by
    apply Prod.ext
    · change x.1 + (z.1 - x.1) = z.1
      abel
    · exact ((quotientHex_eq_iff _ _ _).mp hq).2
  let B := firstBulkTranslatePattern d A
  have hB : hmsosRgPlanarEdges B = F.image (rgTranslatePlanarEdge d) :=
    firstBulkTranslatePattern_edges d A
  refine ⟨B, ?_, ⟨d, firstBulkTranslatePattern_set d A⟩, ?_, ?_⟩
  · have hx' : x ∈ rgPlanarPatternSupport A.val := by
      rw [← hmsosRgPlanarEdges_support, Finset.mem_coe]
      exact hx
    obtain ⟨e, he, hxe⟩ := hx'
    refine ⟨rgTranslatePlanarEdge d e, ?_, ?_⟩
    · rw [firstBulkTranslatePattern_set]
      exact ⟨e, he, rfl⟩
    · exact hxe.elim (fun h => Or.inl ((congrArg (translateHex d) h).trans hzx))
        (fun h => Or.inr ((congrArg (translateHex d) h).trans hzx))
  · rw [← hmsosRgPlanarEdges_card, hB]
    calc
      _ = F.card := Finset.card_image_of_injective F
        (show Function.Injective (rgTranslatePlanarEdge d) from (edgeTranslationEquiv d).injective)
      _ = rgPlanarPatternSize A := hmsosRgPlanarEdges_card A
      _ = rgTorusPatternSize P := (interfaceRgLiftFirstGeometricLift_spec K hK hn T hΛ P hs).2.1.symm
  · rw [hB, Finset.image_image]
    calc
      _ = F.image (projectPeriodicTile n a b) := by
        apply Finset.image_congr
        intro e he
        exact projectPeriodicTile_translate_period d hd e (A.blackFirst e (A.2.1.mem_toFinset.mp he))
      _ = W := himage _

end
end TiltedIsing.Impl.RG
