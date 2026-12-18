-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Ordered allocation costs in the positive source branch -/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The Taylor weight of an ordered allocation is at most one. Its
factorials count source occurrences, including repeated edges. -/
theorem item5_sourceAllocationWeight_le_one {r : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin r) :
    ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)) ≤ 1 := by
  have hprod := Nat.prod_factorial_dvd_factorial_sum
    (s := (Finset.univ : Finset (Fin r))) (f := fun i => (subword e owner i).length)
  rw [item5_sum_subword_length e owner] at hprod
  have hle := Nat.le_of_dvd (Nat.factorial_pos e.length) hprod
  have hreal : (∏ i, ((subword e owner i).length.factorial : ℝ)) ≤ (e.length.factorial : ℝ) := by
    exact_mod_cast hle
  have hpos : (0 : ℝ) < e.length.factorial := by exact_mod_cast Nat.factorial_pos e.length
  exact (mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hpos.le)).trans_eq (inv_mul_cancel₀ hpos.ne')

/-- If every source stays on the marked child, there is exactly one
ordered allocation for that child and its Taylor weight is one. Thus
the full-order part does not pay a polynomial in arity for allocations. -/
theorem item5_sourceAllocationWeight_fullOrder_sum {r : ℕ} (e : SourceWord) (k : Fin r) :
    (∑ owner : Fin e.length → Fin r,
      if (subword e owner k).length = e.length then
        (e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)
      else 0) = 1 := by
  classical
  have hfull (owner : Fin e.length → Fin r) :
      (subword e owner k).length = e.length ↔ owner = fun _ => k := by
    have hc : (subword e owner k).length = Fintype.card {j : Fin e.length // owner j = k} :=
      (Fintype.card_fin _).symm.trans (Fintype.card_congr (item5SubwordSlotEquiv e owner k))
    constructor
    · intro h
      have hcard : Fintype.card {j : Fin e.length // owner j = k} = Fintype.card (Fin e.length) :=
        hc.symm.trans (h.trans (Fintype.card_fin _).symm)
      have hsur := (Fintype.bijective_iff_injective_and_card
        (fun j : {j : Fin e.length // owner j = k} => j.val)).mpr ⟨Subtype.val_injective, hcard⟩
      funext j
      obtain ⟨i, rfl⟩ := hsur.surjective j
      exact i.property
    · rintro rfl
      let E : {j : Fin e.length // (fun _ => k) j = k} ≃ Fin e.length :=
        ⟨Subtype.val, fun j => ⟨j, rfl⟩, fun _ => rfl, fun _ => rfl⟩
      exact hc.trans ((Fintype.card_congr E).trans (Fintype.card_fin _))
  simp only [hfull, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hlen (i : Fin r) :
      (subword e (fun _ => k) i).length = if i = k then e.length else 0 := by
    unfold subword
    by_cases hi : i = k
    · subst i
      simp only [ite_true, List.ofFn_eq_map, List.filterMap_map, Function.comp_apply,
        List.filterMap_eq_map', List.length_map, List.length_finRange]
    · simp [hi, Ne.symm hi, List.ofFn_eq_map, List.filterMap_map, Function.comp_apply]
  simp_rw [hlen]
  rw [Finset.prod_eq_single k]
  · simp [Nat.factorial_ne_zero]
  · intro i _ hi
    simp [hi]
  · simp

/-- Ordered allocations in the lower-order part can be bounded by the
number of all ownership maps. No distinctness of the source edges is
needed, and the count is only polynomial in arity at fixed source order. -/
theorem item5_sourceAllocationWeight_restricted_sum_le {r : ℕ}
    (e : SourceWord) (P : (Fin e.length → Fin r) → Prop) [DecidablePred P] :
    (∑ owner : Fin e.length → Fin r, if P owner then
        (e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)
      else 0) ≤ (r : ℝ) ^ e.length := by
  calc
    _ ≤ ∑ _ : Fin e.length → Fin r, (1 : ℝ) :=
      Finset.sum_le_sum fun owner _ => by
        split
        · exact item5_sourceAllocationWeight_le_one e owner
        · exact zero_le_one
    _ = _ := by simp

/-- The arity polynomial from the lower-order allocations and two
distinguished slots is summable against the common half-geometric
reserve. The reserve can be fixed before the source order. -/
theorem item5_sourceAllocationArity_summable (m : ℕ) :
    Summable (fun r : ℕ => ((r : ℝ) + 2) ^ (m + 2) * (1 / 2 : ℝ) ^ r) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (m + 2)
    (r := (1 / 2 : ℝ)) (by norm_num)
  have ht := (summable_nat_add_iff 2).mpr h
  have he (r : ℕ) :
      ((r : ℝ) + 2) ^ (m + 2) * (1 / 2 : ℝ) ^ r =
        4 * ((r + 2 : ℕ) : ℝ) ^ (m + 2) * (1 / 2 : ℝ) ^ (r + 2) := by
    push_cast
    rw [pow_add]
    ring
  simp_rw [he, mul_assoc]
  exact ht.mul_left 4

end TiltedIsing.Impl.RG.Packet3
