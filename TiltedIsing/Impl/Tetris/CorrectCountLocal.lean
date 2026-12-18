-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.CorrectCountBasic

/-! # Aggregate incidence counts for the one-step enumeration

This module treats the proof of Proposition 2.12 [`prop:correct-count`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- A finite realization of the one-square neighborhood (§2.2 [`sec:enumeration`]). -/
def defectNeighborhood (D : Finset Square) : Finset Square :=
  D.biUnion (fun x => Finset.Icc (x.1 - 1, x.2 - 1) (x.1 + 1, x.2 + 1))

/-- The finite neighborhood is exactly the neighborhood defined by square-star distance. -/
theorem defectNeighborhood_coe (D : Finset Square) :
    (defectNeighborhood D : Set Square) = nbhd1 (D : Set Square) := by
  classical
  ext x
  have hball (y : Square) :
      x ∈ Finset.Icc (y.1 - 1, y.2 - 1) (y.1 + 1, y.2 + 1) ↔ sqStarDist x y ≤ 1 := by
    simp only [Finset.mem_Icc, Prod.le_def, sqStarDist_eq_supDist, max_le_iff]
    omega
  simp only [defectNeighborhood, Finset.mem_coe, Finset.mem_biUnion, hball]
  change (∃ y ∈ D, sqStarDist x y ≤ 1) ↔
    sInf ((fun y => (sqStarDist x y : WithTop ℕ)) '' (D : Set Square)) ≤ 1
  constructor
  · rintro ⟨y, hy, hdist⟩
    exact (sInf_le (Set.mem_image_of_mem _ hy)).trans (by exact_mod_cast hdist)
  · intro hdist
    by_cases hD : D.Nonempty
    · have hnonempty : ((fun y => (sqStarDist x y : WithTop ℕ)) '' (D : Set Square)).Nonempty :=
        hD.to_set.image _
      obtain ⟨y, hy, heq⟩ := csInf_mem hnonempty
      refine ⟨y, hy, ?_⟩
      rw [← heq] at hdist
      change (sqStarDist x y : WithTop ℕ) ≤ ((1 : ℕ) : WithTop ℕ) at hdist
      exact WithTop.coe_le_coe.mp hdist
    · have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      simp [hempty] at hdist

/-- Enlarging the finite energy region beyond the complete defect support leaves the excess
unchanged (the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem preimageExcessOn_eq_of_subset (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D S : Finset Square)
    (hD : defectSupport σ = (D : Set Square)) (hDS : D ⊆ S) :
    preimageExcessOn σ S = preimageExcessOn σ D := by
  classical
  have hdots : (∑ x ∈ D, (dots σ x - 1)) = ∑ x ∈ S, (dots σ x - 1) := by
    apply Finset.sum_subset hDS
    intro x hx hxD
    have hxdef : x ∉ defectSupport σ := by simpa [hD] using hxD
    simp [dots_eq_one_of_not_defect σ hpre.1 x hxdef]
  have hedges : incidentEdges (D : Set Square) (by simp) ⊆
      incidentEdges (S : Set Square) (by simp) := by
    intro e he
    obtain ⟨hadj, htouch, hlex⟩ := (mem_incidentEdges_iff D e).mp he
    exact (mem_incidentEdges_iff S e).mpr
      ⟨hadj, htouch.imp (fun hx => hDS hx) (fun hy => hDS hy), hlex⟩
  have hmin : (∑ e ∈ incidentEdges (D : Set Square) (by simp), arrMin σ e) =
      ∑ e ∈ incidentEdges (S : Set Square) (by simp), arrMin σ e := by
    apply Finset.sum_subset hedges
    intro e he heD
    obtain ⟨hadj, htouch, hlex⟩ := (mem_incidentEdges_iff S e).mp he
    have hnot : ¬ (e.1 ∈ D ∨ e.2 ∈ D) := by
      intro ht
      exact heD ((mem_incidentEdges_iff D e).mpr ⟨hadj, ht, hlex⟩)
    have hx : e.1 ∉ defectSupport σ := by simpa [hD] using (not_or.mp hnot).1
    have hy : e.2 ∉ defectSupport σ := by simpa [hD] using (not_or.mp hnot).2
    exact arrMin_eq_zero_of_not_defect σ h hpre e.1 e.2 hadj hx hy
  simp only [preimageExcessOn, ← hdots, ← hmin]

/-- The total arrow count on any region containing the defect support is at most the
reference arrow count plus the excess (the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem arrowsOn_le_reference_add_excess (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D S : Finset Square)
    (hD : defectSupport σ = (D : Set Square)) (hDS : D ⊆ S) :
    arrowsOn σ (S : Set Square) (by simp) ≤
      arrowsOn (sosSpin h) (S : Set Square) (by simp) + preimageExcessOn σ D := by
  classical
  have hex := preimageExcessOn_eq_finiteEnergyDiff σ h hpre S
  rw [preimageExcessOn_eq_of_subset σ h hpre D S hD hDS,
    energy_eq_dots_add_arrows, energy_eq_dots_add_arrows,
    dotsOn_sosSpin] at hex
  have hdots : S.card ≤ dotsOn σ (S : Set Square) (by simp) := by
    have hsum : (∑ x ∈ S, 1) ≤ ∑ x ∈ S, dots σ x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨k, hk⟩ := dots_odd σ hpre.1 x
      omega
    simpa [dotsOn] using hsum
  have hScard : (Finset.finite_toSet S).toFinset.card = S.card := by simp
  simp only [Nat.cast_add] at hex
  simp at hex
  omega

/-- Each support square belongs to its one-square neighborhood. -/
theorem subset_defectNeighborhood (D : Finset Square) : D ⊆ defectNeighborhood D := by
  intro x hx
  apply Finset.mem_biUnion.mpr
  refine ⟨x, hx, ?_⟩
  simp only [Finset.mem_Icc, Prod.le_def]
  constructor <;> constructor <;> omega

/-- An oriented local edge, with the Boolean choosing its direction. -/
def cornerDirectedEdge (v : Square) (i : Fin 4) (backward : Bool) : Square × Square :=
  if backward then ((cornerEdge v i).2, (cornerEdge v i).1) else cornerEdge v i

private theorem cornerIncidence_injective : Function.Injective
    (fun p : (Square × Fin 4) × Bool =>
      (cornerDirectedEdge p.1.1 p.1.2 p.2, decide (p.1.2.val < 2))) := by
  rintro ⟨⟨⟨vx, vy⟩, i⟩, b⟩ ⟨⟨⟨wx, wy⟩, j⟩, c⟩ he
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    simp_all [cornerDirectedEdge, cornerEdge, Prod.mk.injEq] <;> omega

private theorem cornerSquare_mem_neighborhood (D : Finset Square) (v : Square)
    (hv : v ∈ affectedVertices D) (i : Fin 4) : cornerSquare v i ∈ defectNeighborhood D := by
  obtain ⟨⟨x, j⟩, hxj, rfl⟩ := Finset.mem_image.mp hv
  have hx := (Finset.mem_product.mp hxj).1
  apply Finset.mem_biUnion.mpr
  refine ⟨x, hx, ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [squareCornerVertex, cornerSquare, Finset.mem_Icc, Prod.le_def] <;> omega

private theorem cornerDirectedEdge_mem_neighborhood (D : Finset Square) (v : Square)
    (hv : v ∈ affectedVertices D) (i : Fin 4) (b : Bool) :
    cornerDirectedEdge v i b ∈
      incidentDirectedEdges (defectNeighborhood D : Set Square) (by simp) := by
  have hadj : SqAdj (cornerDirectedEdge v i b).1 (cornerDirectedEdge v i b).2 := by
    fin_cases i <;> cases b <;> norm_num [cornerDirectedEdge, cornerEdge, SqAdj]
  have hc := cornerSquare_mem_neighborhood D v hv
  have hx : (cornerDirectedEdge v i b).1 ∈ defectNeighborhood D := by
    fin_cases i <;> cases b <;>
      first
      | simpa [cornerDirectedEdge, cornerEdge, cornerSquare] using hc 0
      | simpa [cornerDirectedEdge, cornerEdge, cornerSquare] using hc 1
      | simpa [cornerDirectedEdge, cornerEdge, cornerSquare] using hc 2
      | simpa [cornerDirectedEdge, cornerEdge, cornerSquare] using hc 3
  exact incidentDirectedEdges_mem_of_touching (defectNeighborhood D) hadj (Or.inl hx)

/-- Each directed arrow is seen at most twice by affected vertices
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem localArrowCount_sum_le_twice (σ : Cube → Bool) (D : Finset Square) :
    (∑ v ∈ affectedVertices D, localArrowCount σ v) ≤
      2 * arrowsOn σ (defectNeighborhood D : Set Square) (by simp) := by
  classical
  let V := affectedVertices D
  let I := incidentDirectedEdges (defectNeighborhood D : Set Square) (by simp)
  let occurrences := (V.product (Finset.univ : Finset (Fin 4))).product
    (Finset.univ : Finset Bool)
  let code : (Square × Fin 4) × Bool → (Square × Square) × Bool := fun p =>
    (cornerDirectedEdge p.1.1 p.1.2 p.2, decide (p.1.2.val < 2))
  have hsum : (∑ p ∈ occurrences,
      arrows σ (cornerDirectedEdge p.1.1 p.1.2 p.2).1
        (cornerDirectedEdge p.1.1 p.1.2 p.2).2) ≤
      ∑ p ∈ I.product (Finset.univ : Finset Bool), arrows σ p.1.1 p.1.2 := by
    apply Finset.sum_le_sum_of_injOn code
    · exact cornerIncidence_injective.injOn
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hv : p.1.1 ∈ affectedVertices D :=
        (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1
      exact Finset.mem_product.mpr
        ⟨cornerDirectedEdge_mem_neighborhood D _ hv _ _, Finset.mem_univ _⟩
    · intro p hp
      exact le_rfl
    · intro q hq hqimage
      exact Nat.zero_le _
  simpa [occurrences, V, I, Finset.sum_product, cornerDirectedEdge,
    localArrowCount, arrowsOn, Finset.sum_add_distrib, two_mul, Nat.add_comm] using hsum

/-- Aggregate incidence counts at affected vertices
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem localCountTotals (h : Square → ℤ) (σ : Cube → Bool)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square)
    (hD : defectSupport σ = (D : Set Square)) (E : ℕ)
    (hE : preimageExcessOn σ D = E) :
    (affectedVertices D).card ≤ 4 * D.card ∧ 4 * D.card ≤ 2 * E ∧
    (∑ v ∈ affectedVertices D, localDotCount σ v) ≤ 12 * E ∧
    (∑ v ∈ affectedVertices D, localArrowCount σ v) ≤
      2 * arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp) + 2 * E := by
  have hmin := (energyParity σ h hpre D hD.symm).2
  refine ⟨affectedVertices_card_le D, by omega,
    localDotCount_sum_le h σ hpre D hD E hE, ?_⟩
  have harr := arrowsOn_le_reference_add_excess σ h hpre D (defectNeighborhood D)
    hD (subset_defectNeighborhood D)
  rw [hE] at harr
  exact (localArrowCount_sum_le_twice σ D).trans (by omega)

/-- The product of the local counting bounds, with the concrete incidence totals
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem binomialProduct (h : Square → ℤ) (σ : Cube → Bool)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square)
    (hD : defectSupport σ = (D : Set Square)) (E : ℕ)
    (hE : preimageExcessOn σ D = E) :
    let A := 2 * arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp)
    (∏ v ∈ affectedVertices D,
      8 ^ localDotCount σ v *
        Nat.choose (localArrowCount σ v + localDotCount σ v) (localDotCount σ v)) ≤
      2 ^ (36 * E) * Nat.choose (A + 14 * E) (12 * E) ∧
    2 ^ (36 * E) * Nat.choose (A + 14 * E) (12 * E) ≤
      2 ^ (50 * E) * Nat.choose (A + 16 * E) (16 * E) := by
  dsimp only
  obtain ⟨_, _, hd, ha⟩ := localCountTotals h σ hpre D hD E hE
  refine ⟨localBinomialProduct_le (affectedVertices D) (localDotCount σ)
    (localArrowCount σ) _ E hd ha, ?_⟩
  calc
    _ ≤ 2 ^ (36 * E) *
        (2 ^ (14 * E) * Nat.choose
          (2 * arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp) + 16 * E)
          (16 * E)) := Nat.mul_le_mul_left _ (binomialPadding_le _ E)
    _ = _ := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      omega

end TiltedIsing.Impl.Tetris
end
