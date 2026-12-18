-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialMergedFatness

/-! # Six-class merged presentations without a common extending tiling

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Each constituent retains its own six-class
presentation. Only the merged output is required to be a partial matching.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Set
noncomputable section
open scoped Classical
local instance partialPresentationVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Real-valued form of the finite orientation-union count. -/
theorem markedAlignedUnion_exceptional_sum_real {ι : Type*} [Fintype ι]
    {L : AddSubgroup HexCoord} (o : ι → Fin 3)
    (Q : ι → Finset (Sym2 (QuotientHexVertex L))) :
    (∑ i : Fin 6, ((periodicOrientedTiles (markedUnionOrientation i)
      (markedAlignedUnion o Q (markedUnionOrientation i))).card : ℝ)) ≤
      6 * ∑ j : ι, ((periodicOrientedTiles (o j) (Q j)).card : ℝ) := by
  exact_mod_cast markedAlignedUnion_exceptional_sum_le o Q

/-- The source merged geometry prior to regrouping the six orientations.
The index type labels the constituent presentations and is never counted.
Every constituent may have a different perfect reference tiling. -/
structure PartialMarkedUnionData (n Θ₁ Θ₂ : ℕ+) (R δ κ d a : ℝ)
    (U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) where
  Index : Type
  finiteIndex : Fintype Index
  sizes : Index → ℕ
  roots : Index → QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)
  parts : ∀ j, PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ (sizes j) (roots j)
  thin : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
  union_eq : U = (finiteIndex.elems.biUnion fun j => (parts j).tiles) ∪ thin
  matching : TorusPatterns.IsLozengeMatching U
  connected : ((honeycombTorus n Θ₁ Θ₂).induce (TorusPatterns.lozengePatternSupport U : Set _)).Connected
  rooted : root ∈ TorusPatterns.lozengePatternSupport U
  mass_le : (∑ j ∈ finiteIndex.elems, (sizes j : ℝ)) ≤ a * U.card
  thin_le : (thin.card : ℝ) ≤ d * U.card

/-- Regroup all constituent cores by exceptional orientation. The result
has exactly six classes on the original quotient-lozenge carrier. -/
def PartialMarkedUnionData.classes {n Θ₁ Θ₂ : ℕ+} {R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root) (i : Fin 6) : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
  letI := p.finiteIndex
  exact markedAlignedUnion (fun j : p.Index × Fin 6 => (p.parts j.1).orientations j.2)
    (fun j => (p.parts j.1).classes j.2) (markedUnionOrientation i)

/-- All old remainders and the thin-labelled tiles form the new remainder. -/
def PartialMarkedUnionData.remainder {n Θ₁ Θ₂ : ℕ+} {R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root) :
    Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
  letI := p.finiteIndex
  exact p.thin ∪ Finset.univ.biUnion (fun j => (p.parts j).remainder)

/-- Regrouping retains the exact actual output pattern. -/
theorem PartialMarkedUnionData.regroup_union {n Θ₁ Θ₂ : ℕ+} {R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root) :
    U = (Finset.univ.biUnion p.classes) ∪ p.remainder := by
  classical
  letI := p.finiteIndex
  unfold classes
  rw [markedAlignedUnion_six_cover]
  ext e
  rw [iff_of_eq (congrArg (fun T => e ∈ T) p.union_eq)]
  simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,remainder]
  constructor
  · rintro (⟨j,_,he⟩ | he)
    · rw [(p.parts j).union_eq] at he
      simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and] at he
      rcases he with ⟨i,he⟩ | he
      · exact Or.inl ⟨(j,i),he⟩
      · exact Or.inr (Or.inr ⟨j,he⟩)
    · exact Or.inr (Or.inl he)
  · rintro (⟨⟨j,i⟩,he⟩ | (he | ⟨j,he⟩))
    · exact Or.inl ⟨j,Finset.mem_univ _,(p.parts j).subsets.1 i he⟩
    · exact Or.inr he
    · exact Or.inl ⟨j,Finset.mem_univ _,(p.parts j).subsets.2 he⟩

/-- All normalized classes and the remainder are actual subpatterns of U. -/
theorem PartialMarkedUnionData.subsets {n Θ₁ Θ₂ : ℕ+} {R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root) :
    (∀ i, p.classes i ⊆ U) ∧ p.remainder ⊆ U := by
  constructor
  · intro i e he
    apply (iff_of_eq (congrArg (fun T => e ∈ T) p.regroup_union)).mpr
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩)
  · intro e he
    apply (iff_of_eq (congrArg (fun T => e ∈ T) p.regroup_union)).mpr
    exact Finset.mem_union_right _ he

/-- The regrouped remainder has the source mass bound d+aδ. -/
theorem PartialMarkedUnionData.remainder_le {n Θ₁ Θ₂ : ℕ+} {R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root) (hδ : 0 ≤ δ) :
    (p.remainder.card : ℝ) ≤ (d+a*δ) * U.card := by
  letI := p.finiteIndex
  exact markedRemainder_bound_of_sizeSum (fun j => (p.parts j).remainder) p.thin
    p.sizes δ d a U.card hδ (fun j => (p.parts j).remainder_le) p.thin_le p.mass_le

/-- Exceptional-orientation counts add even without any common reference. -/
theorem PartialMarkedUnionData.exceptional_le {n Θ₁ Θ₂ : ℕ+} {R δ κ d a : ℝ}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root) (hκ : 0 ≤ κ) :
    (∑ i : Fin 6, ((periodicOrientedTiles (L := diagonalLattice n Θ₁ Θ₂) (markedUnionOrientation i) (p.classes i)).card : ℝ)) ≤
      6*a*κ*U.card := by
  classical
  letI := p.finiteIndex
  let o := fun j : p.Index × Fin 6 => (p.parts j.1).orientations j.2
  let Q := fun j : p.Index × Fin 6 => (p.parts j.1).classes j.2
  have hh : (∑ i : Fin 6, ((periodicOrientedTiles (L := diagonalLattice n Θ₁ Θ₂)
      (markedUnionOrientation i) (markedAlignedUnion o Q (markedUnionOrientation i))).card : ℝ)) ≤
      6 * ∑ j : p.Index × Fin 6, ((periodicOrientedTiles (L := diagonalLattice n Θ₁ Θ₂)
        (o j) (Q j)).card : ℝ) := by
    exact markedAlignedUnion_exceptional_sum_real (ι := p.Index × Fin 6)
      (L := diagonalLattice n Θ₁ Θ₂) o Q
  have hb : (∑ j : p.Index × Fin 6, ((periodicOrientedTiles (L := diagonalLattice n Θ₁ Θ₂)
      (o j) (Q j)).card : ℝ)) ≤ κ * ∑ j : p.Index, (p.sizes j : ℝ) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (p.parts j).exceptional_le
  have hm : (∑ j : p.Index, (p.sizes j : ℝ)) ≤ a*U.card := p.mass_le
  have hmul := mul_le_mul_of_nonneg_left hm hκ
  change (∑ i : Fin 6, ((periodicOrientedTiles (L := diagonalLattice n Θ₁ Θ₂)
      (markedUnionOrientation i) (markedAlignedUnion o Q (markedUnionOrientation i))).card : ℝ)) ≤ _
  nlinarith

end
end TiltedIsing.Impl.RG

