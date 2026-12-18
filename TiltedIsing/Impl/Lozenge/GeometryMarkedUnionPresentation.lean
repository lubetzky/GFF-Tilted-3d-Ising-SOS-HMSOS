-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMarkedClassUnion

/-! # Six-class presentation of a merged marked support

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: union the witness and fat constituents, put thin tiles
in the remainder, and pay their total mass by twice the merged mass.
The containing tiling is shared by the physical tiles, while constituent
presentation tilings and class labels may all differ.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- The aligned union exceptional count is charged to the total
constituent mass (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedAlignedUnion_exceptional_mass {ι : Type*} [Fintype ι]
    {L : AddSubgroup HexCoord} (o : ι × Fin 6 → Fin 3)
    (P : ι × Fin 6 → Finset (Sym2 (QuotientHexVertex L)))
    (sizes : ι → ℕ) (κ a m : ℝ) (hκ : 0 ≤ κ)
    (hb : ∀ j, (∑ i : Fin 6, ((periodicOrientedTiles (o (j,i)) (P (j,i))).card : ℝ)) ≤ κ * sizes j)
    (hs : (∑ j, (sizes j : ℝ)) ≤ a * m) :
    (∑ i : Fin 6, ((periodicOrientedTiles (markedUnionOrientation i)
      (markedAlignedUnion o P (markedUnionOrientation i))).card : ℝ)) ≤ 6 * a * κ * m := by
  classical
  have hh : (∑ i : Fin 6, ((periodicOrientedTiles (markedUnionOrientation i)
      (markedAlignedUnion o P (markedUnionOrientation i))).card : ℝ)) ≤
      6 * ∑ j : ι × Fin 6, ((periodicOrientedTiles (o j) (P j)).card : ℝ) := by
    exact_mod_cast markedAlignedUnion_exceptional_sum_le o P
  have hb' : (∑ j : ι × Fin 6, ((periodicOrientedTiles (o j) (P j)).card : ℝ)) ≤
      κ * ∑ j, (sizes j : ℝ) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hb j
  calc
    _ ≤ 6 * ∑ j : ι × Fin 6, ((periodicOrientedTiles (o j) (P j)).card : ℝ) := hh
    _ ≤ 6 * (κ * ∑ j, (sizes j : ℝ)) := mul_le_mul_of_nonneg_left hb' (by norm_num)
    _ ≤ 6 * (κ * (a * m)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs hκ) (by norm_num)
    _ = _ := by ring

/-- Merge arbitrary constituent presentations in their actual containing
tiling. No common reference or orientation-label agreement is required
of the chosen presentations (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedUnion_presentation_of_constituents {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (R δ κ d a : ℝ) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ)
    (s : ι → ℕ) (roots : ι → QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (p : ∀ j, PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ (s j) (roots j))
    (ψ : Set (HexVertex × HexVertex)) (hψ : IsPerfectHoneycombMatching ψ)
    (N : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hN : ∀ e ∈ ψ, N.val e.1 = edgeOrientation e.1 e.2)
    (W G : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hW : W = (Finset.univ.biUnion fun j => (p j).tiles) ∪ G)
    (hsub : ∀ e ∈ W, ∃ b ∈ ψ,
      Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(b.1,b.2) = e)
    (hmatch : TorusPatterns.IsLozengeMatching W)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (TorusPatterns.lozengePatternSupport W : Set _)).Connected)
    (hroot : root ∈ TorusPatterns.lozengePatternSupport W)
    (hs : (∑ j, (s j : ℝ)) ≤ a * W.card)
    (hG : (G.card : ℝ) ≤ d * W.card) :
    ∃ q : PeriodicSixUnionPresentation n Θ₁ Θ₂ R (d + a * δ) (6 * a * κ) W.card root,
      q.tiles = W := by
  classical
  let o : ι × Fin 6 → Fin 3 := fun j => (p j.1).orientations j.2
  let P : ι × Fin 6 → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :=
    fun j => (p j.1).classes j.2
  let C : ι × Fin 6 → Finset (FlatDiagonalTorus n Θ₁ Θ₂) := fun j => (p j.1).centers j.2
  let Q := fun i : Fin 6 => markedAlignedUnion o P (markedUnionOrientation i)
  let E := G ∪ Finset.univ.biUnion (fun j => (p j).remainder)
  have hpart (j : ι) : (p j).tiles ⊆ W := by
    rw [hW]
    exact fun e he => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,he⟩)
  have hunion : W = (Finset.univ.biUnion Q) ∪ E := by
    rw [markedAlignedUnion_six_cover]
    ext e
    rw [hW]
    simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,P,E]
    constructor
    · rintro (⟨j,he⟩ | he)
      · rw [(p j).union_eq] at he
        simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and] at he
        rcases he with ⟨i,he⟩ | he
        ·
          exact Or.inl ⟨(j,i),he⟩
        · exact Or.inr (Or.inr ⟨j,he⟩)
      · exact Or.inr (Or.inl he)
    · rintro (⟨⟨j,i⟩,he⟩ | (he | ⟨j,he⟩))
      · exact Or.inl ⟨j,(p j).subsets.1 i he⟩
      · exact Or.inr he
      · exact Or.inl ⟨j,(p j).subsets.2 he⟩
  have hclosure (j : ι × Fin 6) : TorusPatterns.lozengePatternSupport (P j) =
      quotientTilingClosureSupport n Θ₁ Θ₂ ψ (flatTorusBallUnion n Θ₁ Θ₂ (C j : Set _) R) :=
    (p j.1).closure_eq_in_containing_tiling ψ hψ N hN
      (fun e he => hsub e (hpart j.1 he)) j.2
  exact ⟨{
    tiles := W
    classes := Q
    remainder := E
    orientations := markedUnionOrientation
    matching := hmatch
    size_eq := rfl
    union_eq := by
      ext e
      have hh := congrArg (fun T => e ∈ T) hunion
      simpa only [Finset.mem_union,Finset.mem_biUnion] using iff_of_eq hh
    tiling := ψ
    perfect := hψ
    periodic := N
    agreement := hN
    centers := fun i => markedAlignedUnion o C (markedUnionOrientation i)
    subset_tiling := hsub
    connected := hconn
    rooted := hroot
    closure_eq := fun i => markedAlignedUnion_closure n Θ₁ Θ₂ ψ R o C P hclosure _
    remainder_le := markedRemainder_bound_of_sizeSum (fun j => (p j).remainder) G
      s δ d a W.card hδ (fun j => (p j).remainder_le) hG hs
    exceptional_le := markedAlignedUnion_exceptional_mass o P s κ a W.card hκ
      (fun j => (p j).exceptional_le) hs
    },rfl⟩

end
end TiltedIsing.Impl.Lozenge
end
