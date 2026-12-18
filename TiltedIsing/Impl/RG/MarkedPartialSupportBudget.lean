-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialFineBudget

/-! # One rooted net code for the merged partial support

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: connectivity of the merged partial matching gives the
one animal; the constituent estimates supply its area and fine budgets.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Set
noncomputable section
open scoped Classical

/-- Exact seven-support encoding for a merged partial pattern, with all
geometric budgets derived and no common extension hypothesis. -/
theorem PartialMarkedUnionData.budgeted {n Θ₁ Θ₂ : ℕ+} {l R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ*l^2 ≤ 1) (hd : 0 ≤ d) (hdl : d*l^2 ≤ 1) (ha : 0 ≤ a) :
    ∃ P : N.animalShapes ⟨N.triangleOwner root,N.triangleOwner_mem root⟩
        ⌊(2000*a+100)*(U.card : ℝ)/l^2⌋₊,
      (∀ i, periodicSixUnionSupports p.classes p.remainder i ⊆
        (P.val.image Subtype.val).biUnion N.cellTriangles) ∧
      ((N.tupleFineCells (P.val.image Subtype.val)
        (periodicSixUnionSupports p.classes p.remainder)).biUnion N.cellTriangles).card ≤
        ⌊4000000*(a+1)*(l/R+(δ+d)*l^2)*(U.card : ℝ)⌋₊ := by
  classical
  have hcell := p.occupied_budget N hl hsys hR hδ hδl hd hdl
  have hl2 : 0 < l^2 := sq_pos_of_pos (by linarith)
  have hcard : (N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
      (TorusPatterns.lozengePatternSupport U))).card ≤
      ⌊(2000*a+100)*(U.card : ℝ)/l^2⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hl2).mpr (by nlinarith [hcell]))
  let P := N.anchorRegionAnimal_of_card_le (TorusPatterns.lozengePatternSupport U)
    p.connected root p.rooted _ hcard
  have hP : P.val.image Subtype.val =
      N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport U)) :=
    N.occupiedCenterSet_image _
  refine ⟨P,?_,?_⟩
  · intro i v hv
    have hvU : v ∈ TorusPatterns.lozengePatternSupport U := by
      revert hv
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hv
        apply periodicLozengeSupport_mono p.subsets.2
        simpa only [periodicSixUnionSupports,Fin.lastCases_last] using hv
      · intro hv
        apply periodicLozengeSupport_mono (p.subsets.1 j)
        simpa only [periodicSixUnionSupports,Fin.lastCases_castSucc] using hv
    apply Finset.mem_biUnion.mpr
    refine ⟨N.triangleOwner v,?_,(N.mem_cellTriangles _ v).mpr rfl⟩
    rw [hP]
    apply N.supportCells_subset_anchorRegionCells
    exact Finset.mem_image.mpr ⟨v,hvU,rfl⟩
  · apply Nat.le_floor
    have hsub := Finset.card_le_card (N.tupleFineTriangles_subset_sixClass
      (P.val.image Subtype.val) p.classes p.remainder)
    have hsubR : (((N.tupleFineCells (P.val.image Subtype.val)
        (periodicSixUnionSupports p.classes p.remainder)).biUnion N.cellTriangles).card : ℝ) ≤
      (N.sixClassFineTriangles
        (fun i => TorusPatterns.lozengePatternSupport (p.classes i))
        (TorusPatterns.lozengePatternSupport p.remainder)).card := by exact_mod_cast hsub
    exact hsubR.trans (p.fine_budget N hl hsys hR hδ hd ha)

end
end TiltedIsing.Impl.RG

