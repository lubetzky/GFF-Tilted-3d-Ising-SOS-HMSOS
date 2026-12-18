-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesClassAssembly

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance fixedClassAssemblyTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance fixedClassAssemblyVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

private theorem real_card_biUnion_le {α ι : Type*} [Fintype ι] [DecidableEq α]
    (E : ι → Finset α) : ((Finset.univ.biUnion E).card : ℝ) ≤ ∑ j, ((E j).card : ℝ) := by
  exact_mod_cast Finset.card_biUnion_le (s := Finset.univ) (t := E)

/-- Assemble the six fixed classes of an indexed collection of actual periodic stack covers.
Only low components contribute tubes; all high footprints remain in the remainder
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). This helper abstracts the indexing, not the geometry. -/
theorem sosSixClasses_of_stackCovers_fixedLabels
    {n Θ₁ Θ₂ : ℕ+} {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ j, Fintype (κ j)]
    (ψ : Set (HexVertex × HexVertex)) (hψ : IsPerfectHoneycombMatching ψ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ ψ, M.val e.1 = edgeOrientation e.1 e.2)
    (C c R L B d : ℝ) (hC : 0 < C) (hLp : 0 < L) (hBp : 0 < B)
    (T Q : ι → Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ∀ j, κ j → StackCoverPiece)
    (low : ι → Prop)
    (hw : ∀ j, low j → PeriodicStackWitnessConclusion n Θ₁ Θ₂ C c R L B ψ (T j) (Q j) (pieces j))
    (hhigh : ∀ j, ¬ low j → Q j = T j)
    (hTφ : ∀ j, (T j : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : P = Finset.univ.biUnion Q)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (hmass : (∑ j, ((T j).card : ℝ)) ≤ P.card)
    (hgood : (∑ j, if low j then (0 : ℝ) else ((T j).card : ℝ)) ≤ d * P.card)
    (hsys : 2 < flatTorusSystole n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hroot : root ∈ periodicPatternSupport n Θ₁ Θ₂ P) :
    ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R (d + C * L / B)
      (C * R ^ 2 / L) P.card root, p.tiles = periodicTilePattern n Θ₁ Θ₂ P ∧
      p.orientations = (fun j => (sixTubeClassPair j).2) := by
  have hCLB : 0 ≤ C * L / B := div_nonneg (mul_nonneg hC.le hLp.le) hBp.le
  have hCRL : 0 ≤ C * R ^ 2 / L := div_nonneg (mul_nonneg hC.le (sq_nonneg _)) hLp.le
  let U := fun j i => if low j then
    projectedTubeClassTiles n Θ₁ Θ₂ (ψ)
      (retainedRow (pieces j) L) (sixTubeClassPair i) R else ∅
  let E := fun j => if low j then
    periodicRowRemainder n Θ₁ Θ₂ (T j) (pieces j) L else T j
  let Z := fun j i => if low j then
    projectedTubeClassCenters n Θ₁ Θ₂ (retainedRow (pieces j) L) (sixTubeClassPair i) else ∅
  have hdecomp (j : ι) : Q j =
      (Finset.univ.biUnion (U j)) ∪ E j := by
    by_cases hj : low j
    · apply Finset.coe_injective
      simp only [hj, ite_true, U, E]
      rw [(hw j hj).construction, periodicStackEnlargement_class_decomposition]
      simp only [Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true]
    · rw [hhigh j hj]
      simp [U, E, hj]
  have hPE : P = (Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => U j i) ∪
      Finset.univ.biUnion E := by
    rw [hP]
    ext q
    simp only [hdecomp, Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj | hj⟩
      · obtain ⟨i, hi⟩ := hj
        exact Or.inl ⟨i, j, hi⟩
      · exact Or.inr ⟨j, hj⟩
    · rintro (⟨i, j, hij⟩ | ⟨j, hj⟩)
      · exact ⟨j, Or.inl ⟨i, hij⟩⟩
      · exact ⟨j, Or.inr hj⟩
  have hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' ψ := by
    intro q hq
    rw [hP] at hq
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
    by_cases hb : low j
    · exact (hw j hb).in_tiling (hj)
    · exact hTφ j ((hhigh j hb) ▸ hj)
  have hclosure (j : ι) (i : Fin 6) : periodicPatternSupport n Θ₁ Θ₂ (U j i) =
      quotientTilingClosureSupport n Θ₁ Θ₂ (ψ)
        (flatTorusBallUnion n Θ₁ Θ₂ (Z j i : Set _) R) := by
    by_cases hj : low j
    · simp only [U, Z, hj, ite_true]
      exact (periodicTilePattern_support n Θ₁ Θ₂ _).symm.trans
        (projectedTubeClass_support n Θ₁ Θ₂ (ψ)
          hψ
          M hM _ _ R)
    · ext v
      simp [U, Z, hj, periodicPatternSupport, flatTorusBallUnion,
        mem_quotientTilingClosureSupport, tilingClosure, diagonalArea]
  have hclosureAll (i : Fin 6) : periodicPatternSupport n Θ₁ Θ₂
      (Finset.univ.biUnion fun j => U j i) =
      quotientTilingClosureSupport n Θ₁ Θ₂ (ψ)
        (flatTorusBallUnion n Θ₁ Θ₂ (Finset.univ.biUnion (fun j => Z j i) : Set _) R) := by
    have hs := markedPatternSupport_biUnion n Θ₁ Θ₂ (fun j => periodicTilePattern n Θ₁ Θ₂ (U j i))
    have hp : periodicTilePattern n Θ₁ Θ₂ (Finset.univ.biUnion fun j => U j i) =
        Finset.univ.biUnion (fun j => periodicTilePattern n Θ₁ Θ₂ (U j i)) := Finset.biUnion_image
    rw [← periodicTilePattern_support, hp, hs]
    simp only [periodicTilePattern_support, hclosure]
    rw [flatTorusBallUnion_finite_biUnion, quotientTilingClosureSupport_finite_iUnion]
  have hE (j : ι) : ((E j).card : ℝ) ≤
      (if low j then (0 : ℝ) else ((T j).card : ℝ)) + C * L / B * (T j).card := by
    by_cases hj : low j
    · simpa only [E, hj, ite_true, zero_add] using (hw j hj).remainder_size
    · simp only [E, hj, ite_false]
      exact le_add_of_nonneg_right (mul_nonneg hCLB (Nat.cast_nonneg _))
  have hEAll : ((Finset.univ.biUnion E).card : ℝ) ≤ (d + C * L / B) * P.card := by
    calc
      _ ≤ ∑ j, ((E j).card : ℝ) := real_card_biUnion_le E
      _ ≤ ∑ j, ((if low j then (0 : ℝ) else ((T j).card : ℝ)) + C * L / B * (T j).card) :=
        Finset.sum_le_sum (fun j _ => hE j)
      _ = (∑ j, if low j then (0 : ℝ) else ((T j).card : ℝ)) + C * L / B * ∑ j, ((T j).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ d * P.card + C * L / B * (P.card) :=
        add_le_add hgood (mul_le_mul_of_nonneg_left hmass hCLB)
      _ ≤ (d + C * L / B) * P.card := by
        have hh : C * (L / B * P.card) ≤ C * (L / B * P.card) := le_rfl
        calc
          _ = d * P.card + (C) * (L / B * P.card) := by ring
          _ ≤ d * P.card + C * (L / B * P.card) := add_le_add le_rfl hh
          _ = _ := by ring
  have hX (j : ι) : (∑ i : Fin 6, ((periodicOrientedTiles (sixTubeClassPair i).2
      (periodicTilePattern n Θ₁ Θ₂ (U j i))).card : ℝ)) ≤ C * R ^ 2 / L * (T j).card := by
    by_cases hj : low j
    · simpa only [U, hj, ite_true] using (hw j hj).fixedExceptional hsys (mul_nonneg hCRL (Nat.cast_nonneg _))
    · simp only [U, hj, ite_false, periodicTilePattern, Finset.image_empty, periodicOrientedTiles,
        Finset.filter_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero]
      exact mul_nonneg hCRL (Nat.cast_nonneg _)
  have hXAll : (∑ i : Fin 6, ((periodicOrientedTiles (sixTubeClassPair i).2
      (periodicTilePattern n Θ₁ Θ₂ (Finset.univ.biUnion fun j => U j i))).card : ℝ)) ≤
      C * R ^ 2 / L * P.card := by
    have hp (i : Fin 6) : periodicTilePattern n Θ₁ Θ₂ (Finset.univ.biUnion fun j => U j i) =
        Finset.univ.biUnion (fun j => periodicTilePattern n Θ₁ Θ₂ (U j i)) := Finset.biUnion_image
    simp_rw [hp]
    apply (markedClassExceptional_bound_of_sizeSum n Θ₁ Θ₂
      (fun j i => periodicTilePattern n Θ₁ Θ₂ (U j i)) (fun i => (sixTubeClassPair i).2)
      (fun j => (T j).card) (C * R ^ 2 / L) 1 P.card hCRL hX (by simpa using hmass)).trans
    have : C ≤ C := le_rfl
    calc
      1 * (C * R ^ 2 / L) * P.card = (C) * (R ^ 2 / L * P.card) := by ring
      _ ≤ C * (R ^ 2 / L * P.card) := mul_le_mul_of_nonneg_right this (mul_nonneg (div_nonneg (sq_nonneg _) hLp.le) (Nat.cast_nonneg _))
      _ = _ := by ring
  refine ⟨periodicPresentation_of_classes (ψ)
    hψ
    M hM P (Finset.univ.biUnion E)
    (fun i => Finset.univ.biUnion fun j => U j i)
    (fun i => Finset.univ.biUnion fun j => Z j i) (fun i => (sixTubeClassPair i).2)
    hPE hPφ hconn hclosureAll hEAll hXAll root hroot, rfl, rfl⟩

end
end TiltedIsing.Impl.Sos
end
