-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceSharpPrefix
import Mathlib.Tactic

/-! # Abel estimates for an upward-closed finite selection -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- An upward-closed selection from an ordered finite range is a tail, so a
monotone weight and uniform prefix bounds control its complex sum. -/
theorem referenceLattice_complex_abel_filtered_bound
    (a : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) (C : ℝ) (p : ℕ → Prop)
    [DecidablePred p] (hC : 0 ≤ C) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (hp : ∀ i j, i ≤ j → p i → p j)
    (ha : ∀ j ≤ n, ‖∑ i ∈ Finset.range j, a i‖ ≤ C) :
    ‖∑ i ∈ (Finset.range n).filter p, (w i : ℂ) * a i‖ ≤ 2 * C * w 0 := by
  classical
  by_cases hex : ∃ i, i < n ∧ p i
  · let m := Nat.find hex
    have hm : m < n ∧ p m := Nat.find_spec hex
    have hmin : ∀ i < m, ¬ p i := by
      intro i hi hpi
      exact (Nat.find_min' hex ⟨lt_trans hi hm.1, hpi⟩).not_gt hi
    have heq : (Finset.range n).filter p = Finset.Ico m n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hi, hpi⟩
        exact ⟨le_of_not_gt (fun h => hmin i h hpi), hi⟩
      · rintro ⟨hmi, hi⟩
        exact ⟨hi, hp m i hmi hm.2⟩
    rw [heq, Finset.sum_Ico_eq_sum_range]
    have hb := referenceLattice_complex_abel_weighted_tail_bound a w m (n - m) C hC hw hw0
      (by intro j hj; apply ha; omega)
    have hmle : m + (n - m) = n := by omega
    have hwle : w m ≤ w 0 := hw (Nat.zero_le m)
    have hc2 : 0 ≤ 2 * C := by positivity
    exact hb.trans (mul_le_mul_of_nonneg_left hwle hc2)
  · have hz : (Finset.range n).filter p = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨hi, hpi⟩
      exact hex ⟨i, hi, hpi⟩
    rw [hz]
    simpa using mul_nonneg (by positivity : 0 ≤ 2 * C) (hw0 0)

/-- A uniform complex prefix estimate controls the signed quadratic term
after any upward-closed selection of the ordered modes. -/
theorem referenceLattice_signed_trace_bound_of_ordered_prefixes
    (a : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) (C : ℝ) (p : ℕ → Prop)
    [DecidablePred p] (hC : 0 ≤ C) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : w 0 ≤ 1) (hp : ∀ i j, i ≤ j → p i → p j)
    (ha : ∀ j ≤ n, ‖∑ i ∈ Finset.range j, a i‖ ≤ C) (z : ℂ) :
    (∑ i ∈ (Finset.range n).filter p, -2 * (z ^ 2 * ((w i : ℂ) * a i)).re) ≤
      4 * C * ‖z‖ ^ 2 := by
  have hb := referenceLattice_complex_abel_filtered_bound a w n C p hC hw hw0 hp ha
  have hb' : ‖∑ i ∈ (Finset.range n).filter p, (w i : ℂ) * a i‖ ≤ 2 * C :=
    hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hw1 (show 0 ≤ 2 * C by positivity)])
  have hre : -(z ^ 2 * ∑ i ∈ (Finset.range n).filter p, (w i : ℂ) * a i).re ≤
      ‖z‖ ^ 2 * (2 * C) := by
    calc
      _ ≤ ‖z ^ 2 * ∑ i ∈ (Finset.range n).filter p, (w i : ℂ) * a i‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ = ‖z‖ ^ 2 * ‖∑ i ∈ (Finset.range n).filter p, (w i : ℂ) * a i‖ := by
        rw [norm_mul, norm_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb' (sq_nonneg _)
  have hs : (∑ i ∈ (Finset.range n).filter p, (z ^ 2 * ((w i : ℂ) * a i)).re) =
      (z ^ 2 * ∑ i ∈ (Finset.range n).filter p, (w i : ℂ) * a i).re := by
    rw [Finset.mul_sum]
    change (∑ i ∈ (Finset.range n).filter p,
      Complex.reAddGroupHom (z ^ 2 * ((w i : ℂ) * a i))) =
        Complex.reAddGroupHom (∑ i ∈ (Finset.range n).filter p,
          z ^ 2 * ((w i : ℂ) * a i))
    exact (map_sum Complex.reAddGroupHom _ _).symm
  simp only [← Finset.mul_sum, hs]
  linarith

end TiltedIsing.Impl.RG
