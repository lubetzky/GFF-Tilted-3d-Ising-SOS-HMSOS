-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialOccupiedBudget

/-! # The merged fine-triangle budget without extending the output

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. A mixed normalized class cell must be mixed in one
constituent closure, in that constituent's own reference. Remainders
are charged by their tile mass.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Set
noncomputable section
open scoped Classical

/-- The empty support contributes no mixed cells. -/
theorem mixedSupportCells_empty {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) : N.mixedSupportCells ∅ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have h := (Finset.mem_filter.mp hc).2
  unfold FlatTorusNet.supportLabel at h
  split_ifs at h <;> simp_all

/-- The regrouped class support is the union of precisely the selected
constituent class supports. -/
theorem PartialMarkedUnionData.classSupport_eq {n Θ₁ Θ₂ : ℕ+} {R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root) (i : Fin 6) :
    letI := p.finiteIndex
    TorusPatterns.lozengePatternSupport (p.classes i) =
      Finset.univ.biUnion (fun j : p.Index × Fin 6 =>
        if (p.parts j.1).orientations j.2 = markedUnionOrientation i
          then TorusPatterns.lozengePatternSupport ((p.parts j.1).classes j.2) else ∅) := by
  classical
  letI := p.finiteIndex
  ext v
  simp only [TorusPatterns.lozengePatternSupport,Finset.mem_biUnion,Finset.mem_univ,true_and,
    PartialMarkedUnionData.classes,mem_markedAlignedUnion]
  constructor
  · rintro ⟨e,⟨j,hj,he⟩,hv⟩
    exact ⟨j,by
      rw [if_pos hj]
      letI : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _
      exact Finset.mem_biUnion.mpr ⟨e,he,hv⟩⟩
  · rintro ⟨j,hj⟩
    split_ifs at hj with ho
    · letI : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _
      obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hj
      exact ⟨e,⟨j,ho,he⟩,hv⟩
    · simp at hj

/-- Each mixed normalized-class triangle is fine in some constituent's
original six-class presentation. -/
theorem PartialMarkedUnionData.classFine_subset {n Θ₁ Θ₂ : ℕ+} {l R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (i : Fin 6) :
    letI := p.finiteIndex
    N.cellUnionTriangles (N.mixedSupportCells (TorusPatterns.lozengePatternSupport (p.classes i))) ⊆
      Finset.univ.biUnion (fun j : p.Index => N.sixClassFineTriangles
        (fun k => TorusPatterns.lozengePatternSupport ((p.parts j).classes k))
        (TorusPatterns.lozengePatternSupport (p.parts j).remainder)) := by
  classical
  letI := p.finiteIndex
  rw [p.classSupport_eq i]
  intro v hv
  have hh := mixedUnionTriangles_biUnion_subset N
    (fun j : p.Index × Fin 6 => if (p.parts j.1).orientations j.2 = markedUnionOrientation i
      then TorusPatterns.lozengePatternSupport ((p.parts j.1).classes j.2) else ∅) hv
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hh
  by_cases ho : (p.parts j.1).orientations j.2 = markedUnionOrientation i
  · rw [if_pos ho] at hj
    exact Finset.mem_biUnion.mpr ⟨j.1,Finset.mem_univ _,Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨j.2,Finset.mem_univ _,hj⟩)⟩
  · rw [if_neg ho,mixedSupportCells_empty] at hj
    simp [FlatTorusNet.cellUnionTriangles] at hj

/-- The complete merged fine-information budget, derived by adding
constituent budgets rather than choosing a common perfect tiling. -/
theorem PartialMarkedUnionData.fine_budget {n Θ₁ Θ₂ : ℕ+} {l R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R)
    (hδ : 0 ≤ δ) (hd : 0 ≤ d) (ha : 0 ≤ a) :
    ((N.sixClassFineTriangles (fun i => TorusPatterns.lozengePatternSupport (p.classes i))
      (TorusPatterns.lozengePatternSupport p.remainder)).card : ℝ) ≤
        4000000*(a+1)*(l/R+(δ+d)*l^2)*U.card := by
  classical
  letI := p.finiteIndex
  let Q := fun j : p.Index => N.sixClassFineTriangles
    (fun k => TorusPatterns.lozengePatternSupport ((p.parts j).classes k))
    (TorusPatterns.lozengePatternSupport (p.parts j).remainder)
  have hcore : (Finset.univ.biUnion fun i : Fin 6 => N.cellUnionTriangles
      (N.mixedSupportCells (TorusPatterns.lozengePatternSupport (p.classes i)))) ⊆
      Finset.univ.biUnion Q := by
    intro v hv
    obtain ⟨i,_,hv⟩ := Finset.mem_biUnion.mp hv
    exact p.classFine_subset N i hv
  have hrem := N.remainder_supportCover_card_le (by linarith : 1 ≤ l)
    (TorusPatterns.lozengePatternSupport p.remainder)
  have hsum : (∑ j : p.Index, ((Q j).card : ℝ)) ≤
      3000000*(l/R+δ*l^2)*a*U.card := by
    calc
      _ ≤ ∑ j : p.Index, 3000000*(l/R+δ*l^2)*(p.sizes j : ℝ) :=
        Finset.sum_le_sum fun j _ => constituentPresentation_fine_budget (p.parts j) N hl hsys hR hδ
      _ = 3000000*(l/R+δ*l^2) * ∑ j : p.Index, (p.sizes j : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
        have hRp : 0 < R := by nlinarith
        have hmass : (∑ j : p.Index, (p.sizes j : ℝ)) ≤ a*U.card := p.mass_le
        have hm := mul_le_mul_of_nonneg_left hmass
          (show 0 ≤ 3000000*(l/R+δ*l^2) by positivity)
        nlinarith
  have hr : 162*l^2*(TorusPatterns.lozengePatternSupport p.remainder).card ≤
      324*(d+a*δ)*l^2*U.card := by
    rw [TorusPatterns.lozengePatternSupport_card _
      (periodicLozengeMatching_mono p.subsets.2 p.matching)]
    have hm := mul_le_mul_of_nonneg_left (p.remainder_le hδ)
      (show 0 ≤ 324*l^2 by positivity)
    push_cast
    nlinarith
  have hcount : ((N.sixClassFineTriangles
      (fun i => TorusPatterns.lozengePatternSupport (p.classes i))
      (TorusPatterns.lozengePatternSupport p.remainder)).card : ℝ) ≤
      (∑ j : p.Index, ((Q j).card : ℝ)) +
        162*l^2*(TorusPatterns.lozengePatternSupport p.remainder).card := by
    have hc := (Finset.card_union_le
      (Finset.univ.biUnion fun i : Fin 6 => N.cellUnionTriangles
        (N.mixedSupportCells (TorusPatterns.lozengePatternSupport (p.classes i))))
      (N.cellUnionTriangles (N.supportCells (TorusPatterns.lozengePatternSupport p.remainder)))).trans
      (Nat.add_le_add ((Finset.card_le_card hcore).trans Finset.card_biUnion_le) le_rfl)
    have hcR : ((N.sixClassFineTriangles
        (fun i => TorusPatterns.lozengePatternSupport (p.classes i))
        (TorusPatterns.lozengePatternSupport p.remainder)).card : ℝ) ≤
        (∑ j : p.Index, ((Q j).card : ℝ)) +
        (N.cellUnionTriangles (N.supportCells (TorusPatterns.lozengePatternSupport p.remainder))).card := by
      exact_mod_cast hc
    exact hcR.trans (add_le_add le_rfl hrem)
  have hRp : 0 < R := by nlinarith
  have hfactor : 3000000*(l/R+δ*l^2)*a + 324*(d+a*δ)*l^2 ≤
      4000000*(a+1)*(l/R+(δ+d)*l^2) := by
    have hx : 0 ≤ l/R := by positivity
    nlinarith [mul_nonneg ha hx,mul_nonneg ha (mul_nonneg hδ (sq_nonneg l)),
      mul_nonneg hd (sq_nonneg l),mul_nonneg hδ (sq_nonneg l),
      mul_nonneg ha (mul_nonneg hd (sq_nonneg l))]
  have hm := mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg U.card)
  nlinarith

end
end TiltedIsing.Impl.RG

