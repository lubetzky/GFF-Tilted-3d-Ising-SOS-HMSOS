-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumColorCount
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthAllocationSeries

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import Mathlib.Tactic

/-! # Sum the vacuum count over ordered allocations and sibling arities -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem vacuum_emptyChild_count {r : ℕ} (e : SourceWord) (owner : Fin e.length → Fin (r + 1)) :
    r - e.length ≤ (Finset.univ.filter fun i => (subword e owner i).length = 0).card := by
  let used := Finset.univ.image owner
  have hu : used.card ≤ e.length := Finset.card_image_le.trans_eq (by simp)
  have hh : Finset.univ \ used ⊆ Finset.univ.filter (fun i => (subword e owner i).length = 0) := by
    intro i hi
    have hnot := (Finset.mem_sdiff.mp hi).2
    have hempty : IsEmpty {k : Fin e.length // owner k = i} := ⟨fun k =>
      hnot (Finset.mem_image.mpr ⟨k.val, Finset.mem_univ _, k.property⟩)⟩
    have hcard : (subword e owner i).length = Fintype.card {k : Fin e.length // owner k = i} :=
      (Fintype.card_fin _).symm.trans (Fintype.card_congr (item5SubwordSlotEquiv e owner i))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard.trans (Fintype.card_eq_zero_iff.mpr hempty)⟩
  have hc := Finset.card_le_card hh
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, Fintype.card_fin] at hc
  omega

private theorem vacuum_lineReserve (r m : ℕ) (lam δ : ℝ) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hsmall : lam * δ ≤ 1) : lam ^ r * δ ^ (r - m) ≤ (max 1 lam) ^ m := by
  by_cases hr : m ≤ r
  · have he : (lam * δ) ^ (r - m) * lam ^ m = lam ^ r * δ ^ (r - m) := by
      rw [mul_pow, mul_right_comm, ← pow_add, Nat.sub_add_cancel hr]
    rw [← he]
    exact (mul_le_of_le_one_left (pow_nonneg hlam _) (pow_le_one₀ (mul_nonneg hlam hδ) hsmall)).trans
      (pow_le_pow_left₀ hlam (le_max_right ..) _)
  · rw [show r - m = 0 by omega, pow_zero, mul_one]
    exact (pow_le_pow_left₀ hlam (le_max_right 1 lam) _).trans
      (pow_le_pow_right₀ (le_max_left 1 lam) (by omega))

/-- One ordinary smallness bound controls the count at every source
order. Every nonsmall sourced child uses an allocated slot, and all
allocations keep their own Taylor coefficient. This numerical series
includes the one-child complete vacuum history and is valid at zero
ordinary activity. -/
theorem item5_vacuumAllocation_series_le_of_smallness
    (e : SourceWord) (lam δ : ℝ) (G : ENNReal) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (hsmall : lam * δ ≤ 1) :
    let T {r : ℕ} (owner : Fin e.length → Fin (r + 1)) :=
      ENNReal.ofReal ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ))
    (∑' r : ℕ, ∑ owner : Fin e.length → Fin (r + 1),
      T owner * ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) *
        ∏ i, (if (subword e owner i).length = 0 then ENNReal.ofReal δ else 1) *
          G ^ (subword e owner i).length) ≤
      G ^ e.length * ENNReal.ofReal ((max 1 lam) ^ e.length) *
        ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ e.length * (1 / 2 : ℝ) ^ r) := by
  intro T
  let C := G ^ e.length * ENNReal.ofReal ((max 1 lam) ^ e.length)
  have hpoint (r : ℕ) (owner : Fin e.length → Fin (r + 1)) :
      T owner * ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) *
        (∏ i, (if (subword e owner i).length = 0 then ENNReal.ofReal δ else 1) *
          G ^ (subword e owner i).length) ≤ C * ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := by
    let N := (Finset.univ.filter (fun i => (subword e owner i).length = 0)).card
    have hprod : (∏ i, (if (subword e owner i).length = 0 then ENNReal.ofReal δ else 1) *
        G ^ (subword e owner i).length) = ENNReal.ofReal (δ ^ N) * G ^ e.length := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, item5_sum_subword_length,
        ← Finset.prod_filter, Finset.prod_const, ENNReal.ofReal_pow hδ]
    have hT : T owner ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (item5_sourceAllocationWeight_le_one e owner)
    have hprice : lam ^ r * (1 / 2 : ℝ) ^ r * δ ^ N ≤ (max 1 lam) ^ e.length * (1 / 2 : ℝ) ^ r := by
      rw [mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hδ hδ₁ (vacuum_emptyChild_count e owner)) (pow_nonneg hlam _)).trans
        (vacuum_lineReserve r e.length lam δ hlam hδ hsmall)
    rw [hprod]
    calc
      _ ≤ 1 * ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * (ENNReal.ofReal (δ ^ N) * G ^ e.length) :=
        mul_le_mul' (mul_le_mul' hT le_rfl) le_rfl
      _ = G ^ e.length * ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r * δ ^ N) := by
        rw [one_mul, ENNReal.ofReal_mul (p := lam ^ r * (1 / 2 : ℝ) ^ r)
          (q := δ ^ N) (by positivity)]
        ac_rfl
      _ ≤ _ := by
        unfold C
        rw [mul_assoc (G ^ e.length), ← ENNReal.ofReal_mul
          (p := (max 1 lam) ^ e.length) (q := (1 / 2 : ℝ) ^ r) (by positivity)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hprice) _
  rw [← ENNReal.tsum_mul_left (a := C)]
  apply ENNReal.tsum_le_tsum
  intro r
  calc
    _ ≤ ∑ _owner : Fin e.length → Fin (r + 1), C * ENNReal.ofReal ((1 / 2 : ℝ) ^ r) :=
      Finset.sum_le_sum fun owner _ => hpoint r owner
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_left_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      push_cast
      ring

/-- The numerical arity factor is finite at every fixed source order. -/
theorem item5_vacuumAllocation_constant_lt_top (m : ℕ) :
    (∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ m * (1 / 2 : ℝ) ^ r)) < ⊤ := by
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun r => ENNReal.ofReal_le_ofReal ?_)
    (item5_covarianceBirth_allocationConstant_lt_top m)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_left₀ (by positivity) (by linarith : (r : ℝ) + 1 ≤ r + 2) _).trans
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) (Nat.le_succ m))

end TiltedIsing.Impl.RG.Packet3
