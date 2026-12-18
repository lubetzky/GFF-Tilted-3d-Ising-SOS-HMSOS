-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMarkedUnionPresentation
public import TiltedIsing.Impl.Sos.SosMarkedInputFixedFatClasses

/-! # Fixed labels in two-copy SOS witness unions
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The union construction is the marked-union
proof, with its actual orientation equality retained in the conclusion.
The last step reindexes its six slots to the fixed SOS direction labels.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge Set
open scoped Classical
noncomputable section
local instance localityUnionVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- The normalized marked-union construction retains its explicit labels. -/
theorem sosLocality_unionPresentation_normalized {ι : Type*} [Fintype ι]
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
      q.tiles = W ∧ q.orientations = markedUnionOrientation := by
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
    },rfl,rfl⟩

/-- Reindex the normalized slots to the source's fixed six ordered pairs. -/
def sosLocality_fixedSlotEquiv : Fin 6 ≃ Fin 6 where
  toFun := ![1,2,0,5,3,4]
  invFun := ![2,0,1,4,5,3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem sosLocality_fixedSlot_labels (i : Fin 6) :
    markedUnionOrientation (sosLocality_fixedSlotEquiv i) = (sixTubeClassPair i).2 := by
  fin_cases i <;> rfl

/-- Relabelling preserves the exact union, closures and both budgets. -/
def sosLocality_fixedPresentation {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root :=
  { p with
    classes := fun i => p.classes (sosLocality_fixedSlotEquiv i)
    orientations := fun i => p.orientations (sosLocality_fixedSlotEquiv i)
    centers := fun i => p.centers (sosLocality_fixedSlotEquiv i)
    union_eq := by
      rw [p.union_eq]
      congr 1
      ext e
      simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
      exact sosLocality_fixedSlotEquiv.surjective.exists
    closure_eq := fun i => p.closure_eq (sosLocality_fixedSlotEquiv i)
    exceptional_le := by
      let f := fun i => ((periodicOrientedTiles (p.orientations i) (p.classes i)).card : ℝ)
      change (∑ i, f (sosLocality_fixedSlotEquiv i)) ≤ κ * s
      rw [sosLocality_fixedSlotEquiv.sum_comp f]
      exact p.exceptional_le }

end
end TiltedIsing.Impl.Sos
end
