-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetSix
public import TiltedIsing.Impl.Lozenge.TorusPatternCount
public import TiltedIsing.Impl.Lozenge.TorusMatching

/-!
# Source support tuples on the diagonal torus

The six class closures and remainder of §3.1.2 [`sec:fattening`], with the rooted
periodic convention of Lemma 3.9 [`lem:periodic-unions`]; the proof of Lemma 3.9 [`lem:periodic-unions`]. The carrier consists
of actual quotient triangles of the honeycomb, not presentations.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Seven endpoint supports, six classes followed by their remainder
(§3.1.2 [`sec:fattening`]; the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
def periodicSixUnionSupports {L : AddSubgroup HexCoord}
    (U : Fin 6 → Finset (Sym2 (QuotientHexVertex L)))
    (T₀ : Finset (Sym2 (QuotientHexVertex L))) :
    Fin 7 → Finset (QuotientHexVertex L) :=
  Fin.lastCases (TorusPatterns.lozengePatternSupport T₀) (fun i => TorusPatterns.lozengePatternSupport (U i))

/-- The source support family, rooted at a specified elementary quotient
triangle. The witnesses are one periodic tiling and one connected pattern
of `s` lozenges, covered by six radius-`R` ball closures and a remainder
of at most `δs` tiles (§3.1.2 [`sec:fattening`]; Lemma 3.9 [`lem:periodic-unions`]; the proof of Lemma 3.9 [`lem:periodic-unions`]).
The family records only supports, so witnesses are not counted repeatedly. -/
def IsPeriodicSixUnionSupportTuple (n Θ₁ Θ₂ : ℕ+) (R δ : ℝ) (s : ℕ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (V : Fin 7 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) : Prop :=
  ∃ (φ : Set (HexVertex × HexVertex)), IsPerfectHoneycombMatching φ ∧
    ∃ M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂),
    (∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2) ∧
    ∃ (centers : Fin 6 → Finset (FlatDiagonalTorus n Θ₁ Θ₂))
      (W T₀ : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
      (U : Fin 6 → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))),
    TorusPatterns.IsLozengeMatching W ∧ W.card = s ∧
    (∀ e ∈ W, ∃ a ∈ φ,
      Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(a.1, a.2) = e) ∧
    W = (Finset.univ.biUnion U) ∪ T₀ ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (TorusPatterns.lozengePatternSupport W : Set _)).Connected ∧
    root ∈ TorusPatterns.lozengePatternSupport W ∧
    (∀ i, TorusPatterns.lozengePatternSupport (U i) = quotientTilingClosureSupport n Θ₁ Θ₂ φ
      (flatTorusBallUnion n Θ₁ Θ₂ (centers i : Set _) R)) ∧
    (T₀.card : ℝ) ≤ δ * s ∧ V = periodicSixUnionSupports U T₀

/-- The actual supports, rather than their tiling and ball presentations. -/
abbrev periodicSixUnionSupportTuples (n Θ₁ Θ₂ : ℕ+) (R δ : ℝ) (s : ℕ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  {V // IsPeriodicSixUnionSupportTuple n Θ₁ Θ₂ R δ s root V}

/-- Endpoint support is monotone under inclusion of lozenge patterns. -/
theorem periodicLozengeSupport_mono {L : AddSubgroup HexCoord}
    {P Q : Finset (Sym2 (QuotientHexVertex L))} (h : P ⊆ Q) :
    TorusPatterns.lozengePatternSupport P ⊆ TorusPatterns.lozengePatternSupport Q := by
  classical
  intro v hv
  simp only [TorusPatterns.lozengePatternSupport, Finset.mem_biUnion] at hv ⊢
  obtain ⟨e, he, hv⟩ := hv
  exact ⟨e, h he, hv⟩

/-- A subpattern of a quotient lozenge matching is a matching. -/
theorem periodicLozengeMatching_mono {L : AddSubgroup HexCoord}
    {P Q : Finset (Sym2 (QuotientHexVertex L))} (h : P ⊆ Q)
    (hQ : TorusPatterns.IsLozengeMatching Q) : TorusPatterns.IsLozengeMatching P :=
  ⟨fun e he => hQ.1 e (h he), fun e he f hf hef => hQ.2 e (h he) f (h hf) hef⟩

/-- Taking supports commutes with the six-class/remainder union. -/
theorem periodicSixUnionSupports_union {L : AddSubgroup HexCoord}
    (U : Fin 6 → Finset (Sym2 (QuotientHexVertex L)))
    (T₀ : Finset (Sym2 (QuotientHexVertex L))) :
    TorusPatterns.lozengePatternSupport ((Finset.univ.biUnion U) ∪ T₀) =
      (Finset.univ.biUnion fun i => TorusPatterns.lozengePatternSupport (U i)) ∪
        TorusPatterns.lozengePatternSupport T₀ := by
  classical
  ext v
  simp only [TorusPatterns.lozengePatternSupport, Finset.mem_biUnion, Finset.mem_union,
    Finset.mem_univ, true_and]
  aesop

/-- Occupied cells commute with the union of the anchor regions. -/
theorem FlatTorusNet.sixClassCells_eq_unionRegion {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (V₀ : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    N.sixClassCells V V₀ = N.occupiedCells
      (quotientAnchorRegion n Θ₁ Θ₂ ((Finset.univ.biUnion V) ∪ V₀)) := by
  classical
  ext c
  constructor
  · intro hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨i, _, hc⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨hcN, x, hx, hxc⟩ := Finset.mem_filter.mp hc
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      exact Finset.mem_filter.mpr ⟨hcN, x, Set.mem_iUnion₂.mpr
        ⟨v, Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, hv⟩), hxv⟩, hxc⟩
    · obtain ⟨hcN, x, hx, hxc⟩ := Finset.mem_filter.mp hc
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      exact Finset.mem_filter.mpr ⟨hcN, x, Set.mem_iUnion₂.mpr
        ⟨v, Finset.mem_union_right _ hv, hxv⟩, hxc⟩
  · intro hc
    obtain ⟨hcN, x, hx, hxc⟩ := Finset.mem_filter.mp hc
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨hcN, x, Set.mem_iUnion₂.mpr ⟨v, hv, hxv⟩, hxc⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hcN, x, Set.mem_iUnion₂.mpr ⟨v, hv, hxv⟩, hxc⟩)

/-- The image of the subtype animal is the original occupied-cell set. -/
theorem FlatTorusNet.occupiedCenterSet_image {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (A : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    (N.occupiedCenterSet A).image Subtype.val = N.occupiedCells A := by
  classical
  ext c
  simp only [Finset.mem_image, FlatTorusNet.mem_occupiedCenterSet]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact hd
  · intro hc
    exact ⟨⟨c, (Finset.mem_filter.mp hc).1⟩, hc, rfl⟩

/-- A mixed label has a triangle in the support. -/
theorem FlatTorusNet.mixed_cell_meets_support {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (c : FlatDiagonalTorus n Θ₁ Θ₂) (h : N.supportLabel V c = 2) :
    ∃ v ∈ V, v ∈ N.cellTriangles c := by
  classical
  have hd : ¬ Disjoint (N.cellTriangles c) V := by
    intro hd
    simp only [FlatTorusNet.supportLabel] at h
    split_ifs at h <;> simp_all
  obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hd
  exact ⟨v, hv', hv⟩

/-- The actual mixed fine cells are contained in the six mixed-class
cells and the owner cells of the remainder. -/
theorem FlatTorusNet.tupleFineTriangles_subset_sixClass {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    (U : Fin 6 → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (T₀ : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :
    (N.tupleFineCells P (periodicSixUnionSupports U T₀)).biUnion N.cellTriangles ⊆
      N.sixClassFineTriangles (fun i => TorusPatterns.lozengePatternSupport (U i))
        (TorusPatterns.lozengePatternSupport T₀) := by
  classical
  intro v hv
  obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨_, i, hi⟩ := Finset.mem_filter.mp hc
  simp only [FlatTorusNet.sixClassFineTriangles, FlatTorusNet.cellUnionTriangles,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  revert hi
  refine Fin.lastCases ?_ (fun j => ?_) i <;> intro hi
  · have hi' : N.supportLabel (TorusPatterns.lozengePatternSupport T₀) c = 2 := by
      change N.supportLabel (Fin.lastCases _ _ (Fin.last 6)) c = 2 at hi
      rw [Fin.lastCases_last] at hi
      exact hi
    obtain ⟨w, hw, hwc⟩ := N.mixed_cell_meets_support _ c hi'
    apply Or.inr
    refine ⟨c, ?_, hvc⟩
    exact Finset.mem_image.mpr ⟨w, hw, (N.mem_cellTriangles c w).mp hwc⟩
  · have hi' : N.supportLabel (TorusPatterns.lozengePatternSupport (U j)) c = 2 := by
      simpa [periodicSixUnionSupports] using hi
    apply Or.inl
    refine ⟨j, c, ?_, hvc⟩
    exact Finset.mem_filter.mpr ⟨by
      obtain ⟨w, _, hwc⟩ := N.mixed_cell_meets_support _ c hi'
      rw [← (N.mem_cellTriangles c w).mp hwc]
      exact N.triangleOwner_mem w, hi'⟩

/-- The actual source supports satisfy the net-code budgets. Both budgets
are derived from lozenge counts, closure geometry and connectedness; neither
is an additional hypothesis (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem IsPeriodicSixUnionSupportTuple.budgeted {n Θ₁ Θ₂ : ℕ+} {l R δ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    {V : Fin 7 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))}
    (hV : IsPeriodicSixUnionSupportTuple n Θ₁ Θ₂ R δ s root V)
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1) :
    ∃ P : N.animalShapes ⟨N.triangleOwner root, N.triangleOwner_mem root⟩
        ⌊2000 * (s : ℝ) / l ^ 2⌋₊,
      (∀ i, V i ⊆ (P.val.image Subtype.val).biUnion N.cellTriangles) ∧
      ((N.tupleFineCells (P.val.image Subtype.val) V).biUnion N.cellTriangles).card ≤
        ⌊3000000 * (l / R + δ * l ^ 2) * (s : ℝ)⌋₊ := by
  classical
  obtain ⟨φ, hφ, M, hM, centers, W, T₀, U, hWmatch, hsize, htiles,
    hW, hconn, hroot, hclosure, hrem, rfl⟩ := hV
  have hUW : ∀ i, U i ⊆ W := by
    intro i e he
    rw [hW]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)
  have hTW : T₀ ⊆ W := by rw [hW]; exact Finset.subset_union_right
  have hsizeV (i : Fin 6) : ((TorusPatterns.lozengePatternSupport (U i)).card : ℝ) ≤ 2 * s := by
    rw [TorusPatterns.lozengePatternSupport_card _ (periodicLozengeMatching_mono (hUW i) hWmatch)]
    exact_mod_cast Nat.mul_le_mul_left 2 (hsize ▸ Finset.card_le_card (hUW i))
  have hremV : ((TorusPatterns.lozengePatternSupport T₀).card : ℝ) ≤ 2 * δ * s := by
    rw [TorusPatterns.lozengePatternSupport_card _ (periodicLozengeMatching_mono hTW hWmatch)]
    push_cast
    linarith
  have hcells := N.sixClassCells_bound_of_triangle_budgets hl hsys hR hδ hδl
    (Nat.cast_nonneg s) φ hφ centers (fun i => TorusPatterns.lozengePatternSupport (U i))
    (TorusPatterns.lozengePatternSupport T₀) hclosure hsizeV hremV
  have heq : N.sixClassCells (fun i => TorusPatterns.lozengePatternSupport (U i))
      (TorusPatterns.lozengePatternSupport T₀) =
      N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport W)) := by
    rw [N.sixClassCells_eq_unionRegion, hW, periodicSixUnionSupports_union]
  rw [heq] at hcells
  have hl2 : 0 < l ^ 2 := sq_pos_of_pos (by linarith)
  have hcard : (N.occupiedCells
      (quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport W))).card ≤
      ⌊2000 * (s : ℝ) / l ^ 2⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hl2).mpr (by nlinarith [hcells]))
  let P := N.anchorRegionAnimal_of_card_le (TorusPatterns.lozengePatternSupport W) hconn
    root hroot _ hcard
  have hP : P.val.image Subtype.val =
      N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport W)) :=
    N.occupiedCenterSet_image _
  refine ⟨P, ?_, ?_⟩
  · intro i v hv
    have hvW : v ∈ TorusPatterns.lozengePatternSupport W := by
      revert hv
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hv
        apply periodicLozengeSupport_mono hTW
        have hv' : v ∈ periodicSixUnionSupports U T₀ (Fin.last 6) := hv
        simpa only [periodicSixUnionSupports, Fin.lastCases_last] using hv'
      · intro hv
        exact periodicLozengeSupport_mono (hUW j) (by simpa [periodicSixUnionSupports] using hv)
    apply Finset.mem_biUnion.mpr
    refine ⟨N.triangleOwner v, ?_, (N.mem_cellTriangles _ v).mpr rfl⟩
    rw [hP]
    apply N.supportCells_subset_anchorRegionCells
    exact Finset.mem_image.mpr ⟨v, hvW, rfl⟩
  · apply Nat.le_floor
    have hsub := Finset.card_le_card (N.tupleFineTriangles_subset_sixClass
      (P.val.image Subtype.val) U T₀)
    have hbudget := N.sixClassFineTriangles_bound_of_triangle_budgets hl hsys hR hδ
      (Nat.cast_nonneg s) φ hφ centers (fun i => TorusPatterns.lozengePatternSupport (U i))
      (TorusPatterns.lozengePatternSupport T₀) hclosure hsizeV hremV
    have hsubR : (((N.tupleFineCells (P.val.image Subtype.val)
        (periodicSixUnionSupports U T₀)).biUnion N.cellTriangles).card : ℝ) ≤
        (N.sixClassFineTriangles (fun i => TorusPatterns.lozengePatternSupport (U i))
          (TorusPatterns.lozengePatternSupport T₀)).card := by exact_mod_cast hsub
    exact hsubR.trans hbudget

end

end TiltedIsing.Impl.Lozenge
