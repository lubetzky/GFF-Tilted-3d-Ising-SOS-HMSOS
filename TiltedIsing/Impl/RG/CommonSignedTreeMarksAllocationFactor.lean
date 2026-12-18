-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceWordTaylor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass
import Mathlib.Tactic

/-! # Multiplicity factorials of allocated source words -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped BigOperators ENNReal

private theorem count_filterMap_owner {A I : Type*} [DecidableEq A] [DecidableEq I]
    (l : List (I × A)) (i : I) (a : A) :
    (l.filterMap (fun v => if v.1 = i then some v.2 else none)).count a =
      l.count (i, a) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨j, b⟩ := v
    by_cases hji : j = i
    · subst j
      simp [List.filterMap_cons, List.count_cons, ih]
    · simp [List.filterMap_cons, List.count_cons, hji, Ne.symm hji, ih]

private theorem owner_factorial_product {A I : Type*} [DecidableEq A] [DecidableEq I]
    [Fintype I] (l : List (I × A)) :
    (∏ i : I, ∏ a ∈
      ((↑(l.filterMap (fun v => if v.1 = i then some v.2 else none)) :
        Multiset A).toFinsupp).support,
        (((↑(l.filterMap (fun v => if v.1 = i then some v.2 else none)) :
          Multiset A).count a).factorial : ℂ)) =
      ∏ v ∈ (↑l : Multiset (I × A)).toFinsupp.support,
        (((↑l : Multiset (I × A)).count v).factorial : ℂ) := by
  classical
  let μ := (↑l : Multiset (I × A)).toFinsupp
  rw [← Finset.prod_fiberwise μ.support Prod.fst]
  apply Finset.prod_congr rfl
  intro i _
  refine Finset.prod_bij (fun a _ => (i, a)) ?_ ?_ ?_ ?_
  · intro a ha
    simpa [Finset.mem_filter, Finsupp.mem_support_iff, μ, Multiset.toFinsupp_apply,
      count_filterMap_owner] using ha
  · intro a ha b hb hab
    exact congrArg Prod.snd hab
  · rintro ⟨j, a⟩ hj
    obtain ⟨hj, rfl⟩ := Finset.mem_filter.mp hj
    refine ⟨a, ?_, rfl⟩
    simpa [Finsupp.mem_support_iff, μ, Multiset.toFinsupp_apply, count_filterMap_owner] using hj
  · intro a _
    simp only [Multiset.coe_count, count_filterMap_owner]

private theorem child_factorial_mul_wordFactor (l : SourceWord) :
    (l.length.factorial : ℂ) * sourceWordFactor l.get =
      ∏ a ∈ (↑l : Multiset CoefficientRgEdge).toFinsupp.support,
        (((↑l : Multiset CoefficientRgEdge).count a).factorial : ℂ) := by
  rw [sourceWordFactor, counts, List.ofFn_get, mul_div_cancel₀]
  · simp only [Multiset.toFinsupp_apply]
  · exact_mod_cast Nat.factorial_ne_zero l.length

/-- The allocation factorial and the ordering factors on the actual children
combine into the ordering factor on the single alphabet of owners and edges. -/
theorem sourceAllocationFactor_mul_prod_wordFactor {s : ℕ}
    (l : SourceWord) (owner : Fin l.length → Fin s) :
    (sourceAllocationFactor owner : ℂ) *
      (∏ i, sourceWordFactor (subword l owner i).get) =
      let μ := (↑(List.ofFn fun k => (owner k, l.get k)) :
        Multiset (Fin s × CoefficientRgEdge)).toFinsupp
      (∏ v ∈ μ.support, ((μ v).factorial : ℂ)) / (l.length.factorial : ℂ) := by
  classical
  rw [sourceAllocationFactor_eq_subword, mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [child_factorial_mul_wordFactor]
  simp only [subword]
  rw [owner_factorial_product (List.ofFn fun k => (owner k, l.get k))]
  rw [div_eq_inv_mul]
  simp only [Multiset.toFinsupp_apply]

/-- Restrict the combined multiplicity to one owner to recover that
child's source multiplicity, including when its word is empty. -/
theorem counts_subword_eq_curry {s : ℕ} (l : SourceWord)
    (owner : Fin l.length → Fin s) (i : Fin s) :
    counts (subword l owner i).get =
      ((↑(List.ofFn fun k => (owner k, l.get k)) :
        Multiset (Fin s × CoefficientRgEdge)).toFinsupp).curry i := by
  classical
  ext a
  simp only [counts, List.ofFn_get, Finsupp.curry_apply, Multiset.toFinsupp_apply,
    subword, Multiset.coe_count, count_filterMap_owner]

end TiltedIsing.Impl.RG.P188
