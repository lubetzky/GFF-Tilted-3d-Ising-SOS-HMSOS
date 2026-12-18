-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialConstituentBudgets

/-! # The merged occupied-cell budget on arbitrary partial matchings

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Sum cell budgets before grouping references; the final
connected output supplies the one rooted animal containing every cell.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Set
noncomputable section
open scoped Classical
local instance partialOccupiedVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance partialOccupiedPointEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (FlatDiagonalTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Endpoint supports commute with finite unions of partial patterns. -/
theorem partialLozengeSupport_biUnion {ι : Type*} [Fintype ι]
    {L : AddSubgroup HexCoord} (P : ι → Finset (Sym2 (QuotientHexVertex L))) :
    TorusPatterns.lozengePatternSupport (Finset.univ.biUnion P) =
      Finset.univ.biUnion (fun j => TorusPatterns.lozengePatternSupport (P j)) := by
  ext v
  simp only [TorusPatterns.lozengePatternSupport,Finset.mem_biUnion,Finset.mem_univ,true_and]
  aesop

/-- Endpoint supports commute with the thin-remainder union. -/
theorem partialLozengeSupport_union {L : AddSubgroup HexCoord}
    (P G : Finset (Sym2 (QuotientHexVertex L))) :
    TorusPatterns.lozengePatternSupport (P ∪ G) =
      TorusPatterns.lozengePatternSupport P ∪ TorusPatterns.lozengePatternSupport G := by
  ext v
  simp only [TorusPatterns.lozengePatternSupport,Finset.mem_biUnion,Finset.mem_union]
  aesop

/-- Anchor cells commute with adding one remainder support. -/
theorem occupiedAnchorCells_union {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V W : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V ∪ W)) =
      N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ V) ∪
        N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ W) := by
  have he : quotientAnchorRegion n Θ₁ Θ₂ (V ∪ W) =
      quotientAnchorRegion n Θ₁ Θ₂ V ∪ quotientAnchorRegion n Θ₁ Θ₂ W := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,hx⟩ := Set.mem_iUnion₂.mp hx
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨v,hv,hx⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨v,hv,hx⟩)
    · rintro (hx | hx)
      · obtain ⟨v,hv,hx⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion₂.mpr ⟨v,Finset.mem_union_left _ hv,hx⟩
      · obtain ⟨v,hv,hx⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion₂.mpr ⟨v,Finset.mem_union_right _ hv,hx⟩
  rw [he]
  ext c
  simp only [FlatTorusNet.occupiedCells,Finset.mem_filter,Finset.mem_union,
    Set.nonempty_def,Set.mem_inter_iff,Set.mem_union]
  aesop

/-- The final occupied-cell budget depends on total constituent mass and
the thin remainder alone. No common containing tiling appears. -/
theorem PartialMarkedUnionData.occupied_budget {n Θ₁ Θ₂ : ℕ+} {l R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ*l^2 ≤ 1) (hd : 0 ≤ d) (hdl : d*l^2 ≤ 1) :
    l^2 * ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
      (TorusPatterns.lozengePatternSupport U))).card : ℝ) ≤ (2000*a+100)*U.card := by
  classical
  letI := p.finiteIndex
  have he : N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport U)) =
      (Finset.univ.biUnion fun j => N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
        (TorusPatterns.lozengePatternSupport (p.parts j).tiles))) ∪
        N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.thin)) := by
    calc
      _ = N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport
          ((Finset.univ.biUnion fun j => (p.parts j).tiles) ∪ p.thin))) :=
        congrArg (fun T => N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
          (TorusPatterns.lozengePatternSupport T))) p.union_eq
      _ = _ := by
        rw [partialLozengeSupport_union,partialLozengeSupport_biUnion,occupiedAnchorCells_union]
        congr 1
        have hq : quotientAnchorRegion n Θ₁ Θ₂
            (Finset.univ.biUnion fun j : p.Index => TorusPatterns.lozengePatternSupport (p.parts j).tiles) =
            ⋃ j : p.Index, quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport (p.parts j).tiles) := by
          ext x
          simp only [quotientAnchorRegion,Set.mem_iUnion,exists_prop,Finset.mem_biUnion,
            Finset.mem_univ,true_and]
          aesop
        rw [hq,occupiedCells_iUnion]
  have hcount : ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
      (TorusPatterns.lozengePatternSupport U))).card : ℝ) ≤
      (∑ j : p.Index, ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
        (TorusPatterns.lozengePatternSupport (p.parts j).tiles))).card : ℝ)) +
      98*p.thin.card := by
    rw [he]
    have hthin := N.occupiedAnchorRegion_remainder_card_le hl
      (TorusPatterns.lozengePatternSupport p.thin)
    have hsupport := TorusPatterns.lozengePatternSupport_card p.thin
      (periodicLozengeMatching_mono (by
        intro e he
        exact (iff_of_eq (congrArg (fun T => e ∈ T) p.union_eq)).mpr (Finset.mem_union_right _ he)) p.matching)
    rw [hsupport] at hthin
    simp only [← Nat.mul_assoc,show (49 : ℕ)*2 = 98 by decide] at hthin
    have hh := (Finset.card_union_le
      (Finset.univ.biUnion fun j : p.Index => N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
        (TorusPatterns.lozengePatternSupport (p.parts j).tiles)))
      (N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport p.thin)))).trans
        (Nat.add_le_add Finset.card_biUnion_le hthin)
    exact_mod_cast hh
  have hsum : (∑ j : p.Index, l^2 * ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
      (TorusPatterns.lozengePatternSupport (p.parts j).tiles))).card : ℝ)) ≤ 2000*a*U.card := by
    calc
      _ ≤ ∑ j : p.Index, 2000*(p.sizes j : ℝ) :=
        Finset.sum_le_sum fun j _ => constituentPresentation_occupied_budget (p.parts j) N hl hsys hR hδ hδl
      _ = 2000 * ∑ j : p.Index, (p.sizes j : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
        have hm : (∑ j : p.Index, (p.sizes j : ℝ)) ≤ a*U.card := p.mass_le
        nlinarith
  have hthin : l^2*(98*p.thin.card) ≤ 98*U.card := by
    have h₁ := mul_le_mul_of_nonneg_left p.thin_le (show 0 ≤ 98*l^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hdl (show 0 ≤ 98*(U.card : ℝ) by positivity)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hcount (sq_nonneg l)
  rw [mul_add,Finset.mul_sum] at hm
  apply hm.trans
  calc
    _ ≤ 2000*a*(U.card : ℝ)+98*U.card := add_le_add hsum hthin
    _ = (2000*a+98)*(U.card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg U.card)

end
end TiltedIsing.Impl.RG

