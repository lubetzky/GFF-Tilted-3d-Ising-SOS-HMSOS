-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryGrid

/-!
# The six-class support budgets

This file combines the geometric estimates for the six class supports and the
remainder in §3.1.2 [`sec:fattening`]. These are budget lemmas, not the source's full
support-encoding node: connected-animal enumeration is a separate obligation.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set

/-- Recorded cells for six classes and a remainder, §3.1.2 [`sec:fattening`]. -/
def sixClassSupportCells (n : ℕ+) (U : Fin 6 → Finset (HexVertex × HexVertex))
    (T₀ : Finset (HexVertex × HexVertex)) : Finset HexCoord :=
  (Finset.univ.biUnion fun i => supportCells n (triangleSupport (U i))) ∪
    supportCells n (triangleSupport T₀)

/-- Triangles requiring exact membership information in §3.1.2 [`sec:fattening`]: all
mixed cells of every class and all cells meeting the remainder. -/
def sixClassFineTriangles (n : ℕ+) (U : Fin 6 → Finset (HexVertex × HexVertex))
    (T₀ : Finset (HexVertex × HexVertex)) : Finset HexVertex :=
  (Finset.univ.biUnion fun i => mixedGridTriangles n (triangleSupport (U i))) ∪
    gridCover n (triangleSupport T₀)

/-- Fine-information cells: mixed cells of each class and all remainder cells,
§3.1.2 [`sec:fattening`]. -/
def sixClassFineCells (n : ℕ+) (U : Fin 6 → Finset (HexVertex × HexVertex))
    (T₀ : Finset (HexVertex × HexVertex)) : Finset HexCoord :=
  (Finset.univ.biUnion fun i => mixedSupportCells n (triangleSupport (U i))) ∪
    supportCells n (triangleSupport T₀)

/-- The fine-information triangle set is exactly the union of the cells recorded for
fine information, §3.1.2 [`sec:fattening`]. -/
theorem sixClassFineCells_biUnion_eq_fineTriangles (n : ℕ+)
    (U : Fin 6 → Finset (HexVertex × HexVertex)) (T₀ : Finset (HexVertex × HexVertex)) :
    (sixClassFineCells n U T₀).biUnion (cellTriangles n) =
      sixClassFineTriangles n U T₀ := by
  rw [sixClassFineCells, sixClassFineTriangles, Finset.union_biUnion,
    Finset.biUnion_biUnion]
  rfl

/-- Every cell carrying fine data is among the cells recorded for the support animal,
§3.1.2 [`sec:fattening`]. -/
theorem sixClassFineCells_subset_supportCells (n : ℕ+)
    (U : Fin 6 → Finset (HexVertex × HexVertex)) (T₀ : Finset (HexVertex × HexVertex)) :
    sixClassFineCells n U T₀ ⊆ sixClassSupportCells n U T₀ := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hmix⟩
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp hmix).1⟩
  · exact Finset.mem_union_right _ hp

private theorem triangleSupport_union (A B : Finset (HexVertex × HexVertex)) :
    triangleSupport (A ∪ B) = triangleSupport A ∪ triangleSupport B := by
  classical
  simp only [triangleSupport]
  rw [Finset.union_biUnion]

private theorem triangleSupport_biUnion {ι : Type*} [Fintype ι]
    (U : ι → Finset (HexVertex × HexVertex)) :
    triangleSupport (Finset.univ.biUnion U) =
      Finset.univ.biUnion (fun i => triangleSupport (U i)) := by
  classical
  simp only [triangleSupport]
  rw [Finset.biUnion_biUnion]

/-- Cells recorded for the six classes and remainder are precisely those meeting their
combined pattern, §3.1.2 [`sec:fattening`]. -/
theorem sixClassSupportCells_eq_supportCells_of_union (n : ℕ+)
    (W : Finset (HexVertex × HexVertex))
    (U : Fin 6 → Finset (HexVertex × HexVertex))
    (T₀ : Finset (HexVertex × HexVertex))
    (hW : W = (Finset.univ.biUnion U) ∪ T₀) :
    sixClassSupportCells n U T₀ = supportCells n (triangleSupport W) := by
  rw [sixClassSupportCells, hW, triangleSupport_union, triangleSupport_biUnion]
  ext p
  simp [supportCells, Finset.image_union, Finset.biUnion_image]

/-- Adding the occupied-cell estimates for the six classes, §3.1.2 [`sec:fattening`].
The remainder uses at most two cells per tile. -/
theorem sixClassSupportCells_area_bound (n : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (centers : Fin 6 → Set GeometryPlane) {R : ℝ}
    (hR : 0 < R) (hnR : 64 * (n : ℝ) ≤ R)
    (U : Fin 6 → Finset (HexVertex × HexVertex))
    (hU : ∀ i, (U i : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion (centers i) R))
    (T₀ : Finset (HexVertex × HexVertex)) :
    (n : ℝ) ^ 2 * (sixClassSupportCells n U T₀).card ≤
      4096 * (∑ i, ((U i).card : ℝ)) + 2 * (n : ℝ) ^ 2 * T₀.card := by
  have hcount : (sixClassSupportCells n U T₀).card ≤
      (∑ i, (supportCells n (triangleSupport (U i))).card) +
        2 * T₀.card := by
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add
    · exact Finset.card_biUnion_le
    · exact (card_supportCells_le n _).trans (card_triangleSupport_le T₀)
  have hcast : ((sixClassSupportCells n U T₀).card : ℝ) ≤
      (∑ i, ((supportCells n (triangleSupport (U i))).card : ℝ)) +
        2 * T₀.card := by exact_mod_cast hcount
  calc
    _ ≤ (n : ℝ) ^ 2 * ((∑ i, ((supportCells n (triangleSupport (U i))).card : ℝ)) +
        2 * T₀.card) := mul_le_mul_of_nonneg_left hcast (sq_nonneg _)
    _ = (∑ i, (n : ℝ) ^ 2 * (supportCells n (triangleSupport (U i))).card) +
        2 * (n : ℝ) ^ 2 * T₀.card := by rw [mul_add, Finset.mul_sum]; ring
    _ ≤ (∑ i, 4096 * ((U i).card : ℝ)) + 2 * (n : ℝ) ^ 2 * T₀.card := by
      refine add_le_add ?_ le_rfl
      apply Finset.sum_le_sum
      intro i _
      apply card_supportCells_tilingClosure n φ hφ (centers i) hR (by linarith) (U i) (hU i)
    _ = _ := by rw [Finset.mul_sum]

/-- Adding the fine-information triangle estimates, §3.1.2 [`sec:fattening`]. No overlap
multiplicity bound is used for either the ball families or their tiling closures. -/
theorem sixClassFineTriangles_bound (n : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (centers : Fin 6 → Set GeometryPlane) {R : ℝ}
    (hR : 0 < R) (hnR : 64 * (n : ℝ) ≤ R)
    (U : Fin 6 → Finset (HexVertex × HexVertex))
    (hU : ∀ i, (U i : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion (centers i) R))
    (T₀ : Finset (HexVertex × HexVertex)) :
    ((sixClassFineTriangles n U T₀).card : ℝ) ≤
      166400 * (n : ℝ) / R * (∑ i, ((U i).card : ℝ)) + 4 * (n : ℝ) ^ 2 * T₀.card := by
  have hc : (sixClassFineTriangles n U T₀).card ≤
      (∑ i, (mixedGridTriangles n (triangleSupport (U i))).card) +
        4 * (n : ℕ) ^ 2 * T₀.card := by
    apply (Finset.card_union_le _ _).trans
    exact Nat.add_le_add Finset.card_biUnion_le (remainder_gridCover_le n T₀)
  have hc' : ((sixClassFineTriangles n U T₀).card : ℝ) ≤
      (∑ i, ((mixedGridTriangles n (triangleSupport (U i))).card : ℝ)) +
        4 * (n : ℝ) ^ 2 * T₀.card := by exact_mod_cast hc
  calc
    _ ≤ (∑ i, ((mixedGridTriangles n (triangleSupport (U i))).card : ℝ)) +
        4 * (n : ℝ) ^ 2 * T₀.card := hc'
    _ ≤ (∑ i, 166400 * (n : ℝ) / R * ((U i).card : ℝ)) +
        4 * (n : ℝ) ^ 2 * T₀.card := by
      refine add_le_add ?_ le_rfl
      exact Finset.sum_le_sum fun i _ =>
        card_mixedGridTriangles_tilingClosure n φ hφ (centers i) hR hnR (U i) (hU i)
    _ = _ := by rw [Finset.mul_sum]

/-- The geometric budgets of §3.1.2 [`sec:fattening`] at the source's `s`, `δ` scales.
This conditional helper uses class containment to express their total size as at
most `6s`. It does not assert the connected-animal or enumeration clauses of the
source node. -/
theorem sixUnions_supportBudgets_of_subsets (n : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (centers : Fin 6 → Set GeometryPlane) {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hnR : 64 * (n : ℝ) ≤ R)
    (hδn : δ * (n : ℝ) ^ 2 ≤ 1)
    (W T₀ : Finset (HexVertex × HexVertex))
    (U : Fin 6 → Finset (HexVertex × HexVertex))
    (hU : ∀ i, (U i : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion (centers i) R))
    (hUW : ∀ i, U i ⊆ W) (hrem : (T₀.card : ℝ) ≤ δ * W.card) :
    (n : ℝ) ^ 2 * (sixClassSupportCells n U T₀).card ≤ 24578 * W.card ∧
    ((sixClassFineTriangles n U T₀).card : ℝ) ≤
      1000000 * ((n : ℝ) / R + δ * (n : ℝ) ^ 2) * W.card := by
  have hsum : (∑ i, ((U i).card : ℝ)) ≤ 6 * (W.card : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin 6, (W.card : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact_mod_cast Finset.card_le_card (hUW i)
      _ = _ := by simp
  have hrem' : (n : ℝ) ^ 2 * (T₀.card : ℝ) ≤ W.card := by
    calc
      _ ≤ (n : ℝ) ^ 2 * (δ * W.card) := mul_le_mul_of_nonneg_left hrem (sq_nonneg _)
      _ = (δ * (n : ℝ) ^ 2) * W.card := by ring
      _ ≤ 1 * W.card := mul_le_mul_of_nonneg_right hδn (Nat.cast_nonneg _)
      _ = _ := one_mul _
  constructor
  · have h := sixClassSupportCells_area_bound n φ hφ centers hR hnR U hU T₀
    nlinarith
  · have h := sixClassFineTriangles_bound n φ hφ centers hR hnR U hU T₀
    calc
      _ ≤ 166400 * (n : ℝ) / R * (∑ i, ((U i).card : ℝ)) +
          4 * (n : ℝ) ^ 2 * T₀.card := h
      _ ≤ 166400 * (n : ℝ) / R * (6 * W.card) +
          4 * (n : ℝ) ^ 2 * (δ * W.card) := by gcongr
      _ = (998400 * ((n : ℝ) / R) + 4 * δ * (n : ℝ) ^ 2) * W.card := by ring
      _ ≤ _ := by
        gcongr
        have hn : 0 ≤ (n : ℝ) / R := by positivity
        have hd : 0 ≤ δ * (n : ℝ) ^ 2 := mul_nonneg hδ (sq_nonneg _)
        nlinarith

/-- A mixed cell must meet the support whose label it records, §3.1.2 [`sec:fattening`]. -/
theorem supportCell_mem_of_mixed (n : ℕ+) (V : Finset HexVertex) (p : HexCoord)
    (h : supportCellLabel n V p = 2) : p ∈ supportCells n V := by
  have hfull : ¬ cellTriangles n p ⊆ V := by
    intro hf
    have h₁ := (supportCellLabel_full n V p).mpr hf
    rw [h] at h₁
    norm_num at h₁
  have hdis : ¬ Disjoint (cellTriangles n p) V := by
    intro hd
    simp [supportCellLabel, hfull, hd] at h
  obtain ⟨v, hvp, hv⟩ := Finset.not_disjoint_iff.mp hdis
  exact Finset.mem_image.mpr ⟨v, hv, (mem_cellTriangles n p v).mp hvp⟩

/-- Each of the six actual class supports is decoded by the common recorded cells
and fine-information triangles, §3.1.2 [`sec:fattening`]. This links the geometric budgets
to `supportEncoding_injective`, rather than assuming a separate support carrier. -/
theorem classSupport_gridSupported (n : ℕ+)
    (U : Fin 6 → Finset (HexVertex × HexVertex)) (T₀ : Finset (HexVertex × HexVertex))
    (i : Fin 6) :
    triangleSupport (U i) ⊆ (sixClassSupportCells n U T₀).biUnion (cellTriangles n) ∧
      ∀ p ∈ sixClassSupportCells n U T₀,
        supportCellLabel n (triangleSupport (U i)) p = 2 →
          cellTriangles n p ⊆ sixClassFineTriangles n U T₀ := by
  constructor
  · intro v hv
    apply Finset.mem_biUnion.mpr
    refine ⟨supportCell n v, ?_, (mem_cellTriangles n _ v).mpr rfl⟩
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
  · intro p _ hmix v hv
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨supportCell_mem_of_mixed n _ p hmix, hmix⟩, hv⟩

/-- The uncovered remainder uses the same support code: every triangle of every
cell meeting it is included in the fine-information set, §3.1.2 [`sec:fattening`]. -/
theorem remainderSupport_gridSupported (n : ℕ+)
    (U : Fin 6 → Finset (HexVertex × HexVertex)) (T₀ : Finset (HexVertex × HexVertex)) :
    triangleSupport T₀ ⊆ (sixClassSupportCells n U T₀).biUnion (cellTriangles n) ∧
      ∀ p ∈ sixClassSupportCells n U T₀,
        supportCellLabel n (triangleSupport T₀) p = 2 →
          cellTriangles n p ⊆ sixClassFineTriangles n U T₀ := by
  constructor
  · intro v hv
    apply Finset.mem_biUnion.mpr
    refine ⟨supportCell n v, ?_, (mem_cellTriangles n _ v).mpr rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  · intro p _ hmix v hv
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨p, supportCell_mem_of_mixed n _ p hmix, hv⟩

/-- The seven triangle supports used by the source encoding: six class supports and the
uncovered remainder, §3.1.2 [`sec:fattening`]. -/
def sixUnionTriangleSupport (U : Fin 6 → Finset (HexVertex × HexVertex))
    (T₀ : Finset (HexVertex × HexVertex)) (i : Fin 7) : Finset HexVertex :=
  if h : i.val < 6 then triangleSupport (U ⟨i.val, h⟩) else triangleSupport T₀

/-- The seven actual supports inhabit the common code carrier made from their recorded cells
and the cells requiring exact membership data, §3.1.2 [`sec:fattening`]. -/
theorem sixUnionTriangleSupports_gridSupported (n : ℕ+)
    (U : Fin 6 → Finset (HexVertex × HexVertex)) (T₀ : Finset (HexVertex × HexVertex)) :
    ∀ i : Fin 7,
      sixUnionTriangleSupport U T₀ i ⊆
          (sixClassSupportCells n U T₀).biUnion (cellTriangles n) ∧
        ∀ p ∈ sixClassSupportCells n U T₀,
          supportCellLabel n (sixUnionTriangleSupport U T₀ i) p = 2 →
            cellTriangles n p ⊆ sixClassFineTriangles n U T₀ := by
  intro i
  classical
  by_cases hi : i.val < 6
  · let j : Fin 6 := ⟨i.val, hi⟩
    have hsupport : sixUnionTriangleSupport U T₀ i = triangleSupport (U j) := by
      simp [sixUnionTriangleSupport, hi, j]
    rw [hsupport]
    exact ⟨(classSupport_gridSupported n U T₀ j).1,
      (classSupport_gridSupported n U T₀ j).2⟩
  · have hsupport : sixUnionTriangleSupport U T₀ i = triangleSupport T₀ := by
      simp [sixUnionTriangleSupport, hi]
    rw [hsupport]
    exact remainderSupport_gridSupported n U T₀

/-- The actual seven support sets packaged in the common grid-code type, §3.1.2 [`sec:fattening`]. -/
noncomputable def sixUnionTriangleSupportCode (n : ℕ+)
    (U : Fin 6 → Finset (HexVertex × HexVertex)) (T₀ : Finset (HexVertex × HexVertex)) :
    Fin 7 → GridSupported n (sixClassSupportCells n U T₀) (sixClassFineTriangles n U T₀) :=
  fun i => ⟨sixUnionTriangleSupport U T₀ i, sixUnionTriangleSupports_gridSupported n U T₀ i⟩

/-- For fixed recorded cells and fine-information locations, all seven supports
have at most `3^(7 |P|) 2^(7 |B|)` codes, §3.1.2 [`sec:fattening`]. The two preceding lemmas
place the actual six classes and remainder in this carrier. Shape and location
counts for `P` and `B` are not silently included in this fixed-data estimate. -/
theorem sevenSupports_fixedData_card_le (n : ℕ+) (P : Finset HexCoord)
    (B : Finset HexVertex) :
    Nat.card (Fin 7 → GridSupported n P B) ≤ 3 ^ (7 * P.card) * 2 ^ (7 * B.card) := by
  rw [Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  calc
    _ ≤ (3 ^ P.card * 2 ^ B.card) ^ 7 := Nat.pow_le_pow_left (supportEncoding_card_le n P B) 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]; congr 1 <;> congr 1 <;> omega

/-- The code injection makes the supports on a fixed finite grid shape finite. -/
noncomputable instance gridSupportedFintype (n : ℕ+) (P : Finset HexCoord)
    (B : Finset HexVertex) : Fintype (GridSupported n P B) := by
  classical
  letI : Finite (GridSupported n P B) := Finite.of_injective (supportEncoding n P B)
    (supportEncoding_injective n P B)
  exact Fintype.ofFinite _

/-- Possible sets of fine-information cells inside a fixed recorded grid shape,
with at most `K` elementary triangles in total, §3.1.2 [`sec:fattening`]. -/
def supportFineCellSubsets (n : ℕ+) (P : Finset HexCoord) (K : ℕ) :=
  {Q : P.powerset // (Q.val.biUnion (cellTriangles n)).card ≤ K}

/-- The admissible fine-cell sets form a finite type because they are subfamilies of
the finite cell shape, §3.1.2 [`sec:fattening`]. -/
noncomputable instance supportFineCellSubsetsFintype (n : ℕ+) (P : Finset HexCoord)
    (K : ℕ) : Fintype (supportFineCellSubsets n P K) := by
  classical
  letI : Fintype (↥P.powerset) := Fintype.ofFinset P.powerset (by intro Q; rfl)
  unfold supportFineCellSubsets
  infer_instance

/-- The joint code for a fine-cell set and the six class supports plus remainder.
The fine-cell set is a component of the code, rather than a premise fixed in advance,
§3.1.2 [`sec:fattening`]. -/
def sevenSupportsFineCellCode (n : ℕ+) (P : Finset HexCoord) (K : ℕ) :=
  Σ Q : supportFineCellSubsets n P K,
    Fin 7 → GridSupported n P (Q.val.val.biUnion (cellTriangles n))

/-- The joint support-code carrier is finite for a fixed grid shape and fine-triangle
budget, §3.1.2 [`sec:fattening`]. -/
noncomputable instance sevenSupportsFineCellCodeFintype (n : ℕ+) (P : Finset HexCoord)
    (K : ℕ) : Fintype (sevenSupportsFineCellCode n P K) := by
  classical
  letI : ∀ Q : supportFineCellSubsets n P K,
      Fintype (Fin 7 → GridSupported n P (Q.val.val.biUnion (cellTriangles n))) := by
    intro Q
    infer_instance
  unfold sevenSupportsFineCellCode
  infer_instance

/-- The actual seven supports and their fine-cell locations packaged in the dependent code
family, §3.1.2 [`sec:fattening`]. The fine-triangle budget is the only numerical premise. -/
noncomputable def sixUnionSupportEncoding (n : ℕ+)
    (U : Fin 6 → Finset (HexVertex × HexVertex)) (T₀ : Finset (HexVertex × HexVertex))
    (K : ℕ) (hK : (sixClassFineTriangles n U T₀).card ≤ K) :
    sevenSupportsFineCellCode n (sixClassSupportCells n U T₀) K := by
  classical
  refine ⟨⟨⟨sixClassFineCells n U T₀,
    Finset.mem_powerset.mpr (sixClassFineCells_subset_supportCells n U T₀)⟩, ?_⟩, ?_⟩
  · rw [sixClassFineCells_biUnion_eq_fineTriangles]
    exact hK
  · intro i
    refine ⟨sixUnionTriangleSupport U T₀ i, ?_⟩
    refine ⟨(sixUnionTriangleSupports_gridSupported n U T₀ i).1, ?_⟩
    intro p hp hlabel
    rw [sixClassFineCells_biUnion_eq_fineTriangles]
    exact (sixUnionTriangleSupports_gridSupported n U T₀ i).2 p hp hlabel

/-- The dependent code decodes to the seven source triangle supports, §3.1.2 [`sec:fattening`]. -/
theorem sixUnionSupportEncoding_decodes (n : ℕ+)
    (U : Fin 6 → Finset (HexVertex × HexVertex)) (T₀ : Finset (HexVertex × HexVertex))
    (K : ℕ) (hK : (sixClassFineTriangles n U T₀).card ≤ K) (i : Fin 7) :
    ((sixUnionSupportEncoding n U T₀ K hK).2 i).val = sixUnionTriangleSupport U T₀ i := rfl

/-- A fixed connected cell shape with at most `K` fine triangles has at most
`2^|P| 3^(7|P|) 2^(7K)` joint support codes. This counts the dependent choice of
fine-information cells as well as the support bits, §3.1.2 [`sec:fattening`]. -/
theorem sevenSupports_fineCellCode_card_le (n : ℕ+) (P : Finset HexCoord) (K : ℕ) :
    Nat.card (sevenSupportsFineCellCode n P K) ≤
      2 ^ P.card * (3 ^ (7 * P.card) * 2 ^ (7 * K)) := by
  classical
  let M := 3 ^ (7 * P.card) * 2 ^ (7 * K)
  letI : Fintype (↥P.powerset) := Fintype.ofFinset P.powerset (by intro Q; rfl)
  letI : Fintype (supportFineCellSubsets n P K) := by
    unfold supportFineCellSubsets
    infer_instance
  letI : ∀ Q : supportFineCellSubsets n P K,
      Fintype (Fin 7 → GridSupported n P (Q.val.val.biUnion (cellTriangles n))) := by
    intro Q
    infer_instance
  have hQ : Fintype.card (supportFineCellSubsets n P K) ≤ 2 ^ P.card := by
    calc
      _ ≤ Fintype.card P.powerset := Fintype.card_subtype_le _
      _ = P.powerset.card := by simp
      _ = 2 ^ P.card := Finset.card_powerset P
  have hcode (Q : supportFineCellSubsets n P K) :
      Nat.card (Fin 7 → GridSupported n P (Q.val.val.biUnion (cellTriangles n))) ≤ M := by
    have hfixed := sevenSupports_fixedData_card_le n P
      (Q.val.val.biUnion (cellTriangles n))
    have hfixed' : Nat.card (Fin 7 → GridSupported n P
        (Q.val.val.biUnion (cellTriangles n))) ≤
        3 ^ (7 * P.card) * 2 ^ (7 * (Q.val.val.biUnion (cellTriangles n)).card) := hfixed
    have hB : (Q.val.val.biUnion (cellTriangles n)).card ≤ K := Q.property
    have hpow : 2 ^ (7 * (Q.val.val.biUnion (cellTriangles n)).card) ≤ 2 ^ (7 * K) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hnat : Nat.card (Fin 7 → GridSupported n P
        (Q.val.val.biUnion (cellTriangles n))) ≤ M := by
      dsimp [M]
      exact hfixed'.trans (Nat.mul_le_mul_left _ hpow)
    exact hnat
  change Nat.card (sevenSupportsFineCellCode n P K) ≤ 2 ^ P.card * M
  rw [sevenSupportsFineCellCode, Nat.card_sigma]
  calc
    _ ≤ ∑ Q : supportFineCellSubsets n P K, M := by
      apply Finset.sum_le_sum
      intro Q _
      exact hcode Q
    _ = Fintype.card (supportFineCellSubsets n P K) * M := by simp
    _ ≤ 2 ^ P.card * M := Nat.mul_le_mul_right M hQ

/-- The geometric part of §3.1.2 [`sec:fattening`] with the literal `floor(l)` grid.
This converts the integral-side estimates to `Cs/l²` cells and
`C(l/R + δl²)s` fine triangles. It is a budget helper, not the connected-animal
and joint enumeration declaration of the support-encoding source node. -/
theorem sixUnions_supportBudgets_floor (n : ℕ+) {l R δ : ℝ}
    (hl : 2 ≤ l) (hn : (n : ℕ) = ⌊l⌋₊) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (centers : Fin 6 → Set GeometryPlane)
    (W T₀ : Finset (HexVertex × HexVertex))
    (U : Fin 6 → Finset (HexVertex × HexVertex))
    (hU : ∀ i, (U i : Set _) = tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion (centers i) R))
    (hUW : ∀ i, U i ⊆ W) (hrem : (T₀.card : ℝ) ≤ δ * W.card) :
    ((sixClassSupportCells n U T₀).card : ℝ) ≤ 98312 * W.card / l ^ 2 ∧
    ((sixClassFineTriangles n U T₀).card : ℝ) ≤
      1000000 * (l / R + δ * l ^ 2) * W.card := by
  have hlpos : 0 < l := by linarith
  have hRpos : 0 < R := by linarith
  have hnl : (n : ℝ) ≤ l := by
    rw [show (n : ℝ) = (⌊l⌋₊ : ℝ) by exact_mod_cast hn]
    exact Nat.floor_le hlpos.le
  have hln : l ≤ 2 * (n : ℝ) := by
    have hf := Nat.lt_floor_add_one l
    rw [← hn] at hf
    linarith
  have hδn : δ * (n : ℝ) ^ 2 ≤ 1 := by
    apply le_trans _ hδl
    gcongr
  obtain ⟨hc, hf⟩ := sixUnions_supportBudgets_of_subsets n φ hφ centers hRpos hδ
    (by linarith) hδn W T₀ U hU hUW hrem
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos hlpos)).mpr
    have hsquare : l ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    calc
      _ = l ^ 2 * (sixClassSupportCells n U T₀).card := by ring
      _ ≤ (4 * (n : ℝ) ^ 2) * (sixClassSupportCells n U T₀).card :=
        mul_le_mul_of_nonneg_right hsquare (Nat.cast_nonneg _)
      _ = 4 * ((n : ℝ) ^ 2 * (sixClassSupportCells n U T₀).card) := by ring
      _ ≤ 4 * (24578 * (W.card : ℝ)) := mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = _ := by ring
  · apply hf.trans
    gcongr

end TiltedIsing.Impl.Lozenge
