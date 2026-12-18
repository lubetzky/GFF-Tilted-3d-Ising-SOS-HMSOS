-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralGridSeparation
import Mathlib.Tactic

/-! # Disjoint restriction of a multiplication field to its chart boxes -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The contribution of one box is the field restricted to that half-open
box. The cutoffs for distinct pieces may be chosen independently. -/
noncomputable def referenceLatticeChiralGridPiece
    (S : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) {n : ℕ} (i : Fin n × Fin n)
    (F : (ℝ × ℝ) → ℂ) : (ℝ × ℝ) → ℂ :=
  (referenceLatticeChiralGridBox S δ i).indicator F

/-- Distinct chart boxes do not meet, including on their boundaries. -/
theorem referenceLatticeChiralGridBox_eq_of_mem
    (S : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) (hδ : 0 < δ)
    {n : ℕ} {i j : Fin n × Fin n} {x : ℝ × ℝ}
    (hi : x ∈ referenceLatticeChiralGridBox S δ i)
    (hj : x ∈ referenceLatticeChiralGridBox S δ j) : i = j := by
  obtain ⟨h₁, h₂⟩ := (referenceLatticeChiralGridBox_mem_iff S δ hδ i x).mp hi
  obtain ⟨h₃, h₄⟩ := (referenceLatticeChiralGridBox_mem_iff S δ hδ j x).mp hj
  apply Prod.ext <;> apply Fin.ext
  · exact_mod_cast h₁.symm.trans h₃
  · exact_mod_cast h₂.symm.trans h₄

/-- On the cell, a function of the disjoint pieces sums to the corresponding
function of the original field if it vanishes on the zero pieces. -/
theorem referenceLatticeChiralGridPiece_sum_apply
    {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.det ≠ 0)
    (t δ : ℝ) {n : ℕ} (hδ : 0 < δ) (ht : t = δ * n)
    (hB : (t • S).det ≠ 0) (e : ι ≃ Fin n × Fin n)
    (F : (ℝ × ℝ) → ℂ) (g : ℂ → E) (hg : g 0 = 0)
    (x : ℝ × ℝ)
    (hx : x ∈ ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • S) hB)) :
    (∑ i, g (referenceLatticeChiralGridPiece S δ (e i) F x)) = g (F x) := by
  classical
  obtain ⟨j, hj, huniq⟩ := referenceLatticeChiralGridBox_existsUnique S hS t δ n hδ ht hB x hx
  rw [Finset.sum_eq_single (e.symm j)]
  · simpa only [referenceLatticeChiralGridPiece, e.apply_symm_apply] using
      congrArg g (Set.indicator_of_mem hj F)
  · intro i _ hi
    have hni : x ∉ referenceLatticeChiralGridBox S δ (e i) := by
      intro hm
      exact hi (e.eq_symm_apply.mpr (huniq (e i) hm))
    simp [referenceLatticeChiralGridPiece, Set.indicator_of_notMem hni, hg]
  · simp

/-- Weighted absolute values of the active fields sum pointwise to at most
the largest individual budget. This also holds outside the cell. -/
theorem referenceLatticeChiralGridPiece_weighted_enorm_sum_le
    {ι : Type*} [Fintype ι]
    (S : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) (hδ : 0 < δ)
    {n : ℕ} (e : ι ↪ Fin n × Fin n) (F : (ℝ × ℝ) → ℂ)
    (active : ι → Prop) [DecidablePred active] (w u : ι → ℝ≥0∞) (η : ℝ≥0∞)
    (hF : ∀ i x, x ∈ referenceLatticeChiralGridBox S δ (e i) → ‖F x‖ₑ ≤ u i)
    (hu : ∀ i, active i → w i * u i ≤ η) (x : ℝ × ℝ) :
    (∑ i, w i * ‖if active i then referenceLatticeChiralGridPiece S δ (e i) F x else 0‖ₑ) ≤ η := by
  classical
  by_cases hx : ∃ i, x ∈ referenceLatticeChiralGridBox S δ (e i) ∧ active i
  · obtain ⟨i, hi, hact⟩ := hx
    rw [Finset.sum_eq_single i]
    · simp only [if_pos hact, referenceLatticeChiralGridPiece, Set.indicator_of_mem hi]
      exact (mul_le_mul' (show w i ≤ w i from le_rfl) (hF i x hi)).trans (hu i hact)
    · intro j _ hj
      by_cases hactj : active j
      · have hnj : x ∉ referenceLatticeChiralGridBox S δ (e j) := by
          intro hh
          exact hj (e.injective (referenceLatticeChiralGridBox_eq_of_mem S δ hδ hh hi))
        simp [hactj, referenceLatticeChiralGridPiece, Set.indicator_of_notMem hnj]
      · simp [hactj]
    · simp
  · have hz (i : ι) :
        (if active i then referenceLatticeChiralGridPiece S δ (e i) F x else 0) = 0 := by
      split
      · rename_i hi
        apply Set.indicator_of_notMem
        exact fun h => hx ⟨i, h, hi⟩
      · rfl
    simp [hz]

end TiltedIsing.Impl.RG
