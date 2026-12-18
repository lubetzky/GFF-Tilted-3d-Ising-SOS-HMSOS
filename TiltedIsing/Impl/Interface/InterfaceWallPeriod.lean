-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceThirdStageCover

/-! # Period invariance of projected vertical walls

The representative of a quotient column can be changed by a physical period
without changing the projected tiles of its complete vertical wall.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The projected tiles of a wall are exactly the projections of its reference faces. -/
theorem mem_projectedVerticalWall_iff {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (hG : IsGraphConfiguration φ.1) (x : Square) (w : Fin 2) (t : PeriodicTile n a b) :
    t ∈ projectedPieceTiles n a b (.inr (verticalWallRow φ.1 x w)) ↔
      ∃ z : ℤ, IsSurfacePlaquette φ.1 (x.1, x.2, z) (verticalWallNormal w) ∧
        faceTile n a b ((((x.1, x.2, z), verticalWallNormal w)), true) = t := by
  constructor
  · intro ht
    simp only [projectedPieceTiles, Finset.mem_image, StraightRow.tiles] at ht
    obtain ⟨e, ⟨k, hk, rfl⟩, he⟩ := ht
    refine ⟨TiltedIsing.columnHeight φ.1 x - 1 - k,
      verticalWallRow_face hG hφ x w k (Finset.mem_range.mp hk), ?_⟩
    simpa only [faceTile, verticalWallRow_tile] using he
  · rintro ⟨z, hz, ht⟩
    obtain ⟨k, hk, he⟩ := exists_verticalWallRow_tile hG hφ x z w hz
    simp only [projectedPieceTiles, Finset.mem_image, StraightRow.tiles]
    refine ⟨_, ⟨k, Finset.mem_range.mpr hk, rfl⟩, ?_⟩
    simpa only [faceTile, he] using ht

/-- Physical period translations preserve the projected complete wall. -/
theorem projectedVerticalWall_add_period {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (hG : IsGraphConfiguration φ.1) (x : Square) (w : Fin 2) (γ : Cube)
    (hγ : γ ∈ physicalLattice n a b) :
    projectedPieceTiles n a b (.inr (verticalWallRow φ.1 (x + (γ.1, γ.2.1)) w)) =
      projectedPieceTiles n a b (.inr (verticalWallRow φ.1 x w)) := by
  have forward (x : Square) (γ : Cube) (hγ : γ ∈ physicalLattice n a b) :
      projectedPieceTiles n a b (.inr (verticalWallRow φ.1 x w)) ⊆
        projectedPieceTiles n a b (.inr (verticalWallRow φ.1 (x + (γ.1, γ.2.1)) w)) := by
    intro t ht
    obtain ⟨z, hz, he⟩ := (mem_projectedVerticalWall_iff φ hφ hG x w t).mp ht
    have hq : (((x.1, x.2, z), verticalWallNormal w), true) ∈ orientedReferenceFaces φ.1 := by
      rcases hz with ⟨h₁, h₂⟩
      exact ⟨by simp [IsReferencePlaquette, h₁, h₂], h₁⟩
    have hq' := mem_orientedReferenceFaces_translate hφ hq hγ
    have hz' := (orientedReferenceFace_positive_of_monotone φ.1 hφ _ hq').2
    have ht' := faceTile_translate hφ hq hγ
    apply (mem_projectedVerticalWall_iff φ hφ hG _ w t).mpr
    refine ⟨z + γ.2.2, ?_, ?_⟩
    · simpa [Prod.add_def] using hz'
    · simpa [Prod.add_def] using ht'.trans he
  apply Finset.Subset.antisymm
  · have h := forward (x + (γ.1, γ.2.1)) (-γ) ((physicalLattice n a b).neg_mem hγ)
    simpa [Prod.add_def] using h
  · exact forward x γ hγ

/-- Choosing the canonical slot representative does not change the projected wall. -/
theorem projectedVerticalWall_slotRep {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (hG : IsGraphConfiguration φ.1) (x : Square) (w : Fin 2) :
    projectedPieceTiles n a b
        (.inr (verticalWallRow φ.1 (slotRep (QuotientAddGroup.mk x : VSlot n a b)) w)) =
      projectedPieceTiles n a b (.inr (verticalWallRow φ.1 x w)) := by
  let r := slotRep (QuotientAddGroup.mk x : VSlot n a b)
  have hm : (QuotientAddGroup.mk r : VSlot n a b) = QuotientAddGroup.mk x := mk_slotRep _
  have hr : r - x ∈ (axisPeriodMap n a b 2).range := QuotientAddGroup.eq_iff_sub_mem.mp hm
  obtain ⟨γ, hγ, he⟩ := exists_physicalPeriod_of_mem_range hr
  have hx : x + (γ.1, γ.2.1) = r := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;>
      have := congrArg Prod.fst he <;> have := congrArg Prod.snd he <;> simp_all
  simpa only [hx] using projectedVerticalWall_add_period φ hφ hG x w γ hγ

end
end TiltedIsing.Impl.Interface
