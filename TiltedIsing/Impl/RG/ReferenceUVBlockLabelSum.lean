-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBlockLabelCount
public import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic

/-! # Cancellation of the bare factorials after grouping by block orders -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- The orders of a label allocation are the sizes of its fibers. -/
@[expose] noncomputable def referenceUV_labelAllocationDegrees {I : Type*} {r : ℕ}
    (p : Fin r → I) (i : I) : ℕ :=
  Nat.card {j // p j = i}

/-- Summing the factorial-weighted allocations of bare labels yields
one copy for each tuple of incoming orders. This lemma applies to the
coupling labels and to the source labels independently. -/
theorem referenceUV_labelAllocations_weightedSum
    {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}
    (M : (I → ℕ) → ℝ≥0∞) :
    (∑ p : Fin r → I, ENNReal.ofReal
      ((∏ i, (((referenceUV_labelAllocationDegrees p) i).factorial : ℝ)) / (r.factorial : ℝ)) *
      M (referenceUV_labelAllocationDegrees p)) =
      ∑ e ∈ (Fintype.piFinset (fun _ : I => Finset.range (r+1))).filter
        (fun e => (∑ i, e i) = r), M e := by
  classical
  let D := referenceUV_labelAllocationDegrees (I := I) (r := r)
  let E := (Fintype.piFinset (fun _ : I => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
  let w (e : I → ℕ) := ENNReal.ofReal ((∏ i, ((e i).factorial : ℝ)) / (r.factorial : ℝ))
  let F := fun e => w e * M e
  have hmem (p : Fin r → I) (_ : p ∈ (Finset.univ : Finset (Fin r → I))) : D p ∈ E := by
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      change Nat.card {j // p j = i} ≤ r
      have hc := Fintype.card_le_of_injective (fun x : {j // p j = i} => x.val) Subtype.val_injective
      simpa only [Fintype.card_fin, Nat.card_eq_fintype_card] using hc
    · show (∑ i, Nat.card {j // p j = i}) = r
      rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv p), Nat.card_fin]
  change (∑ p : Fin r → I, (F ∘ D) p) = ∑ e ∈ E, M e
  rw [← Finset.sum_fiberwise_of_maps_to hmem (F ∘ D)]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' : (∑ i, e i) = r := (Finset.mem_filter.mp he).2
  let P := (Finset.univ : Finset (Fin r → I)).filter (fun p => D p = e)
  have hw (p : Fin r → I) (hp : p ∈ P) : (F ∘ D) p = F e :=
    congrArg F (Finset.mem_filter.mp hp).2
  change (∑ p ∈ P, (F ∘ D) p) = M e
  rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul]
  have hcount : P.card * (∏ i, (e i).factorial) = r.factorial := by
    have hf (p : Fin r → I) : D p = e ↔ ∀ i, Nat.card {j // p j = i} = e i :=
      ⟨fun h i => congrFun h i, funext⟩
    unfold P
    simp_rw [hf]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact referenceUV_blockLabelCount e he'
  have hc : ENNReal.ofReal (P.card : ℝ) * w e = 1 := by
    have hcr : (P.card : ℝ) * (∏ i, ((e i).factorial : ℝ)) = (r.factorial : ℝ) := by
      exact_mod_cast hcount
    have hpos : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    rw [show w e = ENNReal.ofReal ((∏ i, ((e i).factorial : ℝ)) / (r.factorial : ℝ)) from rfl,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_div_assoc, hcr, div_self hpos.ne',
      ENNReal.ofReal_one]
  unfold F
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, hc, one_mul]

end TiltedIsing.Impl.RG
