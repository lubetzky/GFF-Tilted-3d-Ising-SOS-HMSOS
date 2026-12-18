-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMarkedReferenceTransport

/-! # Orientation-aligned unions of constituent cores

The proof of Lemma 4.12 [`lem:marked-union-envelopes`] groups constituent cores by exceptional orientation.
Presentations need not use the same ordering of their six classes.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- The exceptional orientation attached to a normalized class. Two
slots per orientation retain the six-class source carrier (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def markedUnionOrientation (i : Fin 6) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- A canonical class slot for an exceptional orientation. -/
def markedUnionSlot (o : Fin 3) : Fin 6 := ⟨o.val, lt_trans o.isLt (by decide)⟩

@[simp] theorem markedUnionOrientation_slot (o : Fin 3) :
    markedUnionOrientation (markedUnionSlot o) = o := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt o.isLt

/-- Collect the finite pieces having the specified exceptional orientation,
without counting representations or repeated tiles (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def markedAlignedUnion {ι α : Type*} [Fintype ι] [DecidableEq α]
    (o : ι → Fin 3) (P : ι → Finset α) (k : Fin 3) : Finset α :=
  (Finset.univ.filter fun j => o j = k).biUnion P

/-- Membership retains the original constituent and its orientation. -/
theorem mem_markedAlignedUnion {ι α : Type*} [Fintype ι] [DecidableEq α]
    (o : ι → Fin 3) (P : ι → Finset α) (k : Fin 3) (e : α) :
    e ∈ markedAlignedUnion o P k ↔ ∃ j, o j = k ∧ e ∈ P j := by
  simp [markedAlignedUnion]

/-- Normalization loses no piece, regardless of its former class label. -/
theorem markedAlignedUnion_six_cover {ι α : Type*} [Fintype ι] [DecidableEq α]
    (o : ι → Fin 3) (P : ι → Finset α) :
    Finset.univ.biUnion (fun i : Fin 6 => markedAlignedUnion o P (markedUnionOrientation i)) =
      Finset.univ.biUnion P := by
  ext e
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,mem_markedAlignedUnion]
  constructor
  · rintro ⟨i,j,_,he⟩
    exact ⟨j,he⟩
  · rintro ⟨j,he⟩
    exact ⟨markedUnionSlot (o j),j,markedUnionOrientation_slot (o j) |>.symm,he⟩

/-- The normalized exceptional count is bounded by a fixed multiple of
all constituent exceptional counts. Overlaps are charged only once in
each united class (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedAlignedUnion_exceptional_le {ι : Type*} [Fintype ι]
    {L : AddSubgroup HexCoord} (o : ι → Fin 3)
    (P : ι → Finset (Sym2 (QuotientHexVertex L))) (k : Fin 3) :
    (periodicOrientedTiles k (markedAlignedUnion o P k)).card ≤
      ∑ j, (periodicOrientedTiles (o j) (P j)).card := by
  have heq : periodicOrientedTiles k (markedAlignedUnion o P k) =
      (Finset.univ.filter fun j => o j = k).biUnion (fun j => periodicOrientedTiles (o j) (P j)) := by
    ext e
    simp only [periodicOrientedTiles,Finset.mem_filter,mem_markedAlignedUnion,
      Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨j,hj,he⟩,ho⟩
      exact ⟨j,hj,he,hj ▸ ho⟩
    · rintro ⟨j,hj,he,ho⟩
      exact ⟨⟨j,hj,he⟩,hj ▸ ho⟩
  rw [heq]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

/-- A uniform six-class bound, allowing repeated normalized orientations. -/
theorem markedAlignedUnion_exceptional_sum_le {ι : Type*} [Fintype ι]
    {L : AddSubgroup HexCoord} (o : ι → Fin 3)
    (P : ι → Finset (Sym2 (QuotientHexVertex L))) :
    (∑ i : Fin 6, (periodicOrientedTiles (markedUnionOrientation i)
      (markedAlignedUnion o P (markedUnionOrientation i))).card) ≤
      6 * ∑ j, (periodicOrientedTiles (o j) (P j)).card := by
  calc
    _ ≤ ∑ _i : Fin 6, ∑ j, (periodicOrientedTiles (o j) (P j)).card :=
      Finset.sum_le_sum fun i _ => markedAlignedUnion_exceptional_le o P _
    _ = _ := by simp

/-- Ball unions retain exactly the aligned union of their constituent
cores, with no choice of a common planar lift (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem flatTorusBallUnion_markedAlignedUnion {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (o : ι → Fin 3)
    (C : ι → Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (k : Fin 3) (R : ℝ) :
    flatTorusBallUnion n Θ₁ Θ₂ (markedAlignedUnion o C k : Set _) R =
      ⋃ j : {j // o j = k}, flatTorusBallUnion n Θ₁ Θ₂ (C j.val : Set _) R := by
  classical
  ext x
  simp only [flatTorusBallUnion,Set.mem_iUnion,exists_prop,Finset.mem_coe,
    mem_markedAlignedUnion]
  constructor
  · rintro ⟨c,⟨j,hj,hc⟩,hx⟩
    exact ⟨⟨j,hj⟩,c,hc,hx⟩
  · rintro ⟨j,c,hc,hx⟩
    exact ⟨c,⟨j.val,j.property,hc⟩,hx⟩

/-- Classwise closure is preserved after aligning exceptional
orientations and uniting all cores in one containing tiling. -/
theorem markedAlignedUnion_closure {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (ψ : Set (HexVertex × HexVertex)) (R : ℝ)
    (o : ι → Fin 3) (C : ι → Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    (P : ι → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hP : ∀ j, TorusPatterns.lozengePatternSupport (P j) =
      quotientTilingClosureSupport n Θ₁ Θ₂ ψ (flatTorusBallUnion n Θ₁ Θ₂ (C j : Set _) R))
    (k : Fin 3) :
    TorusPatterns.lozengePatternSupport (markedAlignedUnion o P k) =
      quotientTilingClosureSupport n Θ₁ Θ₂ ψ
        (flatTorusBallUnion n Θ₁ Θ₂ (markedAlignedUnion o C k : Set _) R) := by
  classical
  have hU : markedAlignedUnion o P k = Finset.univ.biUnion (fun j : {j // o j = k} => P j.val) := by
    ext e
    simp only [mem_markedAlignedUnion,Finset.mem_biUnion,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,he⟩; exact ⟨⟨j,hj⟩,he⟩
    · rintro ⟨j,he⟩; exact ⟨j.val,j.property,he⟩
  rw [hU,flatTorusBallUnion_markedAlignedUnion]
  ext v
  have hsup : v ∈ TorusPatterns.lozengePatternSupport
      (Finset.univ.biUnion fun j : {j // o j = k} => P j.val) ↔
      ∃ j : {j // o j = k}, v ∈ TorusPatterns.lozengePatternSupport (P j.val) := by
    simp only [TorusPatterns.lozengePatternSupport,Finset.mem_biUnion,Finset.mem_univ,true_and]
    aesop
  rw [hsup]
  simp_rw [hP]
  constructor
  · rintro ⟨j,hv⟩
    obtain ⟨u,e,he,hu,hq⟩ := (mem_quotientTilingClosureSupport n Θ₁ Θ₂ ψ _ _).mp hv
    apply (mem_quotientTilingClosureSupport n Θ₁ Θ₂ ψ _ _).mpr
    refine ⟨u,e,?_,hu,hq⟩
    rw [Set.preimage_iUnion,tilingClosure_iUnion]
    exact Set.mem_iUnion.mpr ⟨j,he⟩
  · intro hv
    obtain ⟨u,e,he,hu,hq⟩ := (mem_quotientTilingClosureSupport n Θ₁ Θ₂ ψ _ _).mp hv
    rw [Set.preimage_iUnion,tilingClosure_iUnion] at he
    obtain ⟨j,he⟩ := Set.mem_iUnion.mp he
    exact ⟨j,(mem_quotientTilingClosureSupport n Θ₁ Θ₂ ψ _ _).mpr ⟨u,e,he,hu,hq⟩⟩

end
end TiltedIsing.Impl.Lozenge
end
