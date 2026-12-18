-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberPatchBudget

/-! # Uniform incidence bound on physical reference patches

See the proof of Lemma 2.15 [`lem:quotient-one-step`]; the proof of Proposition 3.23 [`prop:interface-first-fiber`]. We count the complete two-square
footprint, rather than only the required one-square arrows, obtaining the
absolute upper bound 25. This is a geometric input, not an activity bound.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- At most 25 column orbits within two square-star steps of a column.
Taking the image retains the estimate even when periods identify offsets. -/
def quotientColumnBall2 (Q : FiniteTransverseQuotient) (v : TransverseQuotientSites Q) :
    Finset (TransverseQuotientSites Q) :=
  (Finset.Icc ((-2, -2) : Square) (2, 2)).image
    (fun d => v + QuotientAddGroup.mk d)

theorem quotientColumnBall2_card_le (Q : FiniteTransverseQuotient)
    (v : TransverseQuotientSites Q) : (quotientColumnBall2 Q v).card ≤ 25 := by
  apply Finset.card_image_le.trans
  norm_num [Finset.card_Icc_prod, Int.card_Icc]

/-- A two-square neighborhood membership has an actual supported witness,
including for infinite lifted supports. -/
theorem mem_nbhd2_exists {D : Set Square} {x : Square} (hx : x ∈ nbhd2 D) :
    ∃ y ∈ D, sqStarDist x y ≤ 2 := by
  have hlt : sqStarDistToSet x D < (3 : WithTop ℕ) :=
    lt_of_le_of_lt hx (by norm_num)
  obtain ⟨r, ⟨y, hy, rfl⟩, hr⟩ := sInf_lt_iff.mp hlt
  refine ⟨y, hy, ?_⟩
  change (sqStarDist x y : WithTop ℕ) < (3 : WithTop ℕ) at hr
  have h : sqStarDist x y < 3 := by exact_mod_cast hr
  omega

/-- Every footprint incidence can be witnessed by a supported column in a
fixed 25-element ball read from the face orbit. -/
theorem thirdStageQuotientFootprint_incidence_witness (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (q : QuotientOrientedFace Q) (hq : q ∈ thirdStageQuotientFootprint Q S D) :
    ∃ v ∈ D, v ∈ quotientColumnBall2 Q (quotientFaceColumn Q q) := by
  obtain ⟨r, hr, rfl⟩ := hq
  have hx : squareOfCube r.1.1 ∈ nbhd2 (quotientSupportLift Q D) := by
    have hm := hr.2
    rcases r with ⟨⟨c, j⟩, b⟩
    fin_cases j
    · exact hm.1
    · exact hm.1
    · exact hm
  obtain ⟨y, hy, hdist⟩ := mem_nbhd2_exists hx
  refine ⟨QuotientAddGroup.mk y, hy, Finset.mem_image.mpr
    ⟨y - squareOfCube r.1.1, ?_, ?_⟩⟩
  · rw [sqStarDist_eq_supDist] at hdist
    have h₁ := (le_max_left _ _).trans hdist
    have h₂ := (le_max_right _ _).trans hdist
    simp only [Finset.mem_Icc, Prod.le_def]
    change (-2 ≤ y.1 - (squareOfCube r.1.1).1 ∧
      -2 ≤ y.2 - (squareOfCube r.1.1).2) ∧
      (y.1 - (squareOfCube r.1.1).1 ≤ 2 ∧ y.2 - (squareOfCube r.1.1).2 ≤ 2)
    constructor <;> constructor <;> omega
  · change QuotientAddGroup.mk (squareOfCube r.1.1) +
        QuotientAddGroup.mk (y - squareOfCube r.1.1) = QuotientAddGroup.mk y
    exact (map_add (QuotientAddGroup.mk' Q.periods) (squareOfCube r.1.1)
      (y - squareOfCube r.1.1)).symm.trans (by simp)

/-- Distinct compatible supports use distinct witness columns. Thus each
physical face orbit belongs to at most 25 complete two-square footprints. -/
theorem compatible_thirdStageQuotientFootprint_incidence_le
    (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (hF : QuotientActualSupportsCompatible F) (q : QuotientOrientedFace Q) :
    (F.filter (fun D : Finset (TransverseQuotientSites Q) =>
      q ∈ thirdStageQuotientFootprint Q S (D : Set _))).card ≤ 25 := by
  let A := F.filter (fun D : Finset (TransverseQuotientSites Q) =>
    q ∈ thirdStageQuotientFootprint Q S (D : Set _))
  have hex (D : Finset (TransverseQuotientSites Q)) (hD : D ∈ A) :
      ∃ v ∈ D, v ∈ quotientColumnBall2 Q (quotientFaceColumn Q q) := by
    have hqD : q ∈ thirdStageQuotientFootprint Q S (D : Set _) :=
      (Finset.mem_filter.mp hD).2
    obtain ⟨v, hv, hball⟩ := thirdStageQuotientFootprint_incidence_witness Q S
      (D : Set (TransverseQuotientSites Q)) q hqD
    exact ⟨v, hv, hball⟩
  let f : Finset (TransverseQuotientSites Q) → TransverseQuotientSites Q :=
    fun D => if hD : D ∈ A then Classical.choose (hex D hD) else 0
  have hf (D : Finset (TransverseQuotientSites Q)) (hD : D ∈ A) :
      f D ∈ D ∧ f D ∈ quotientColumnBall2 Q (quotientFaceColumn Q q) := by
    simp only [f, dif_pos hD]
    exact Classical.choose_spec (hex D hD)
  apply (Finset.card_le_card_of_injOn f (fun D hD => (hf D hD).2) ?_).trans
    (quotientColumnBall2_card_le Q _)
  intro D hD E hE heq
  by_contra hne
  have h := hF D (Finset.mem_filter.mp hD).1 E (Finset.mem_filter.mp hE).1 hne
    (f D) (hf D hD).1 (f E) (hf E hE).1
  exact h (Or.inl heq)

/-- The portion of a full reference footprint in a finite physical face patch.
The count includes dots and complete walls, so it also bounds any subset
of required reference arrows contained in the footprint. -/
def interfaceFirstBudgetFootprintCount (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S))
    (D : Finset (TransverseQuotientSites Q)) : ℕ :=
  (W.filter (fun q => q.val ∈ thirdStageQuotientFootprint Q S (D : Set _))).card

/-- The complete-footprint incidence budget is uniform over references,
periods and offsets. It requires only the source family compatibility. -/
theorem compatible_interfaceFirstBudgetFootprintCount_sum_le
    (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferenceFace Q S))
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (hF : QuotientActualSupportsCompatible F) :
    (∑ D ∈ F, interfaceFirstBudgetFootprintCount Q S W D) ≤ 25 * W.card := by
  simp only [interfaceFirstBudgetFootprintCount, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    (∑ q ∈ W, ∑ D ∈ F,
        if q.val ∈ thirdStageQuotientFootprint Q S (D : Set _) then 1 else 0) ≤
        ∑ _q ∈ W, 25 := by
          apply Finset.sum_le_sum
          intro q _
          simpa only [Finset.card_filter] using
            compatible_thirdStageQuotientFootprint_incidence_le Q S F hF q.val
    _ = 25 * W.card := by simp [Nat.mul_comm]

end
end TiltedIsing.Impl.Interface
