-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialCodes

/-! # Exact codes of actual merged partial matchings

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. A chosen constituent presentation supplies a code, but
decoding retains only the actual merged pattern, so different presentations
never add counting multiplicity.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Set
noncomputable section
open scoped Classical
local instance partialPatternCodeVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Integer occupied-cell budget from the total constituent mass. -/
def partialMarkedCellBudget (l a : ℝ) (s : ℕ) : ℕ := ⌊(2000*a+100)*(s : ℝ)/l^2⌋₊

/-- Integer fine-information budget from the summed constituent boundaries. -/
def partialMarkedFineBudget (l R δ d a : ℝ) (s : ℕ) : ℕ :=
  ⌊4000000*(a+1)*(l/R+(δ+d)*l^2)*(s : ℝ)⌋₊

/-- Six supported partial matchings on the actual regrouped supports. -/
def PartialMarkedUnionData.classMatchings {n Θ₁ Θ₂ : ℕ+} {R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root) :
    PeriodicSixSupportMatchings n Θ₁ Θ₂ (fun i => TorusPatterns.lozengePatternSupport (p.classes i)) :=
  fun i => periodicPatternMatching ⟨p.classes i,
    periodicLozengeMatching_mono (p.subsets.1 i) p.matching,rfl⟩

/-- The actual oriented-tile budget bounds the selected exceptional edges. -/
theorem PartialMarkedUnionData.exceptional_budget {n Θ₁ Θ₂ : ℕ+} {R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root) (hκ : 0 ≤ κ) :
    (periodicExceptionalSelection n Θ₁ Θ₂ markedUnionOrientation
      (fun i => TorusPatterns.lozengePatternSupport (p.classes i)) p.classMatchings).card ≤
      ⌊(6*a*κ)*(U.card : ℝ)⌋₊ := by
  apply Nat.le_floor
  apply le_trans _ (p.exceptional_le hκ)
  rw [periodicExceptionalSelection_card,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  exact_mod_cast periodicPattern_exceptional_card_le n Θ₁ Θ₂ (markedUnionOrientation i) _
    ⟨p.classes i,periodicLozengeMatching_mono (p.subsets.1 i) p.matching,rfl⟩

/-- The two exact triangle-support budgets used by the matching count. -/
theorem PartialMarkedUnionData.support_budgets {n Θ₁ Θ₂ : ℕ+} {R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root) (hδ : 0 ≤ δ) :
    (∑ i : Fin 6, ((TorusPatterns.lozengePatternSupport (p.classes i)).card : ℝ)) ≤ 12*U.card ∧
      ((TorusPatterns.lozengePatternSupport p.remainder).card : ℝ) ≤ 2*(d+a*δ)*U.card := by
  constructor
  · have hi (i : Fin 6) : ((TorusPatterns.lozengePatternSupport (p.classes i)).card : ℝ) ≤ 2*U.card := by
      rw [TorusPatterns.lozengePatternSupport_card _ (periodicLozengeMatching_mono (p.subsets.1 i) p.matching)]
      exact_mod_cast Nat.mul_le_mul_left 2 (Finset.card_le_card (p.subsets.1 i))
    calc
      _ ≤ ∑ _i : Fin 6, 2*(U.card : ℝ) := Finset.sum_le_sum fun i _ => hi i
      _ = _ := by simp; ring
  · rw [TorusPatterns.lozengePatternSupport_card _ (periodicLozengeMatching_mono p.subsets.2 p.matching)]
    push_cast
    linarith [p.remainder_le hδ]

/-- Exact support tuple in the raw net-code carrier; no containing perfect
tiling of U is required or stored in this code. -/
def PartialMarkedUnionData.budgetedSupports {n Θ₁ Θ₂ : ℕ+} {l R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ*l^2 ≤ 1) (hd : 0 ≤ d) (hdl : d*l^2 ≤ 1) (ha : 0 ≤ a) :
    PartialMarkedBudgetedSupports N ⟨N.triangleOwner root,N.triangleOwner_mem root⟩
      (partialMarkedCellBudget l a U.card) (partialMarkedFineBudget l R δ d a U.card) (d+a*δ) U.card :=
  ⟨⟨periodicSixUnionSupports p.classes p.remainder,p.budgeted N hl hsys hR hδ hδl hd hdl ha⟩,by
    simpa only [periodicSixUnionSupports,Fin.lastCases_castSucc,
      show (6 : Fin 7) = Fin.last 6 by decide,Fin.lastCases_last] using p.support_budgets hδ⟩

/-- The combined support and matching code of a merged partial pattern. -/
def PartialMarkedUnionData.combinedCode {n Θ₁ Θ₂ : ℕ+} {l R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ*l^2 ≤ 1) (hd : 0 ≤ d) (hdl : d*l^2 ≤ 1)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) :
    PartialMarkedCombinedCodes N ⟨N.triangleOwner root,N.triangleOwner_mem root⟩
      (partialMarkedCellBudget l a U.card) (partialMarkedFineBudget l R δ d a U.card)
      (d+a*δ) (6*a*κ) U.card := by
  let V := p.budgetedSupports N hl hsys hR hδ hδl hd hdl ha
  have hclass : (fun i => V.val.val i.castSucc) =
      (fun i => TorusPatterns.lozengePatternSupport (p.classes i)) := by
    funext i
    change periodicSixUnionSupports p.classes p.remainder i.castSucc = _
    exact Fin.lastCases_castSucc i
  have hrem : V.val.val 6 = TorusPatterns.lozengePatternSupport p.remainder := by
    change periodicSixUnionSupports p.classes p.remainder (Fin.last 6) = _
    exact Fin.lastCases_last
  exact ⟨V,markedUnionOrientation,
    periodicSixTransport hclass.symm ⟨p.classMatchings,p.exceptional_budget hκ⟩,
    periodicSupportTransport hrem.symm (periodicPatternMatching
      ⟨p.remainder,periodicLozengeMatching_mono p.subsets.2 p.matching,rfl⟩)⟩

/-- Every decoded tile is the original merged tile, and every merged
tile is retained, regardless of overlaps between the six classes. -/
theorem PartialMarkedUnionData.decode_combinedCode {n Θ₁ Θ₂ : ℕ+} {l R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ*l^2 ≤ 1) (hd : 0 ≤ d) (hdl : d*l^2 ≤ 1)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) :
    partialMarkedCombinedDecode (p.combinedCode N hl hsys hR hδ hδl hd hdl ha hκ) = U := by
  unfold partialMarkedCombinedDecode combinedCode
  simp only [periodicSixTransport_pattern,periodicSupportTransport_pattern,
    classMatchings,periodicMatchingPattern_patternMatching]
  exact p.regroup_union.symm

end
end TiltedIsing.Impl.RG

