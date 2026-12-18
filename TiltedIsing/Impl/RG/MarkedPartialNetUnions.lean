-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialMatchingFatness

/-! # Net labels of unions from different partial-matching references

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. A mixed cell of a union is mixed for at least one
constituent. Thus the net-code budget can be charged to constituent
closures in their own references, without extending the merged pattern.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Set
noncomputable section
open scoped Classical
local instance partialNetPointEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (FlatDiagonalTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Mixed labels in a finite union come from a mixed constituent label. -/
theorem mixedSupportCells_biUnion_subset {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+} {l : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : ι → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    N.mixedSupportCells (Finset.univ.biUnion V) ⊆
      Finset.univ.biUnion (fun j => N.mixedSupportCells (V j)) := by
  classical
  intro c hc
  obtain ⟨hc,hlabel⟩ := Finset.mem_filter.mp hc
  obtain ⟨v,hv,hvc⟩ := N.mixed_cell_meets_support _ c hlabel
  obtain ⟨j,_,hv⟩ := Finset.mem_biUnion.mp hv
  have hfull : ¬ N.cellTriangles c ⊆ V j := by
    intro h
    have hbig : N.cellTriangles c ⊆ Finset.univ.biUnion V := by
      intro w hw
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h hw⟩
    have h1 := (N.supportLabel_full _ c).mpr hbig
    rw [h1] at hlabel
    contradiction
  have hdisj : ¬ Disjoint (N.cellTriangles c) (V j) := by
    intro h
    exact Finset.disjoint_left.mp h hvc hv
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hc,?_⟩⟩
  simp only [FlatTorusNet.supportLabel,if_neg hfull,if_neg hdisj]

/-- Fine triangles in mixed union cells are charged to mixed constituent
cells. No relationship between their containing reference tilings is used. -/
theorem mixedUnionTriangles_biUnion_subset {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+} {l : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : ι → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    N.cellUnionTriangles (N.mixedSupportCells (Finset.univ.biUnion V)) ⊆
      Finset.univ.biUnion (fun j => N.cellUnionTriangles (N.mixedSupportCells (V j))) := by
  classical
  intro v hv
  obtain ⟨c,hc,hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨j,_,hc⟩ := Finset.mem_biUnion.mp (mixedSupportCells_biUnion_subset N V hc)
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨c,hc,hv⟩⟩

/-- Actual anchor regions commute with finite unions of triangle supports. -/
theorem quotientAnchorRegion_biUnion {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+)
    (V : ι → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    quotientAnchorRegion n Θ₁ Θ₂ (Finset.univ.biUnion V) =
      ⋃ j, quotientAnchorRegion n Θ₁ Θ₂ (V j) := by
  ext x
  simp only [quotientAnchorRegion,Set.mem_iUnion,exists_prop,Finset.mem_biUnion,
    Finset.mem_univ,true_and]
  aesop

/-- The occupied cells of a finite union are the union of its occupied
cells; this holds even when the constituent regions overlap. -/
theorem occupiedCells_iUnion {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+} {l : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l)
    (A : ι → Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    N.occupiedCells (⋃ j, A j) = Finset.univ.biUnion (fun j => N.occupiedCells (A j)) := by
  classical
  ext c
  simp only [FlatTorusNet.occupiedCells,Finset.mem_filter,Finset.mem_biUnion,
    Finset.mem_univ,true_and,Set.nonempty_def,Set.mem_inter_iff,Set.mem_iUnion]
  aesop

/-- Occupied anchor cells commute with finite support unions. -/
theorem occupiedAnchorCells_biUnion {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+} {l : ℝ} (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : ι → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (Finset.univ.biUnion V)) =
      Finset.univ.biUnion (fun j => N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V j))) := by
  rw [quotientAnchorRegion_biUnion,occupiedCells_iUnion]

end
end TiltedIsing.Impl.RG

