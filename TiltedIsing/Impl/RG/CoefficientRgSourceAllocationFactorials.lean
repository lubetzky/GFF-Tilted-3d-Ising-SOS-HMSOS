-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Factorial weights of allocations of labelled sources -/

public section

namespace TiltedIsing.Impl.RG

open Classical

private theorem card_sourceFiber_cons {I : Type*} [DecidableEq I] {m : ℕ}
    (a i : I) (owner : Fin m → I) :
    Fintype.card {j : Fin (m + 1) // (Fin.cons a owner : Fin (m + 1) → I) j = i} =
      (if a = i then 1 else 0) + Fintype.card {j : Fin m // owner j = i} := by
  simpa only [Fin.cons_zero, Fin.cons_succ, Finset.sum_boole, Nat.cast_id, Fintype.card_subtype] using
    (Fin.sum_univ_succ (fun j : Fin (m + 1) =>
      if (Fin.cons a owner : Fin (m + 1) → I) j = i then (1 : ℕ) else 0))

private theorem sum_card_sourceFiber {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (owner : Fin m → I) :
    ∑ i, Fintype.card {j : Fin m // owner j = i} = m := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv owner), Fintype.card_fin]

private theorem sourceFiber_factorial_cons {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (a : I) (owner : Fin m → I) :
    (∏ i : I, (Fintype.card {j : Fin (m + 1) // (Fin.cons a owner : Fin (m + 1) → I) j = i}).factorial) =
      (Fintype.card {j : Fin m // owner j = a} + 1) *
        ∏ i : I, (Fintype.card {j : Fin m // owner j = i}).factorial := by
  let f (i : I) := (Fintype.card {j : Fin m // owner j = i}).factorial
  let f' (i : I) := (Fintype.card {j : Fin (m + 1) // (Fin.cons a owner : Fin (m + 1) → I) j = i}).factorial
  change ∏ i, f' i = _ * ∏ i, f i
  rw [← Finset.prod_erase_mul _ f' (Finset.mem_univ a),
    ← Finset.prod_erase_mul _ f (Finset.mem_univ a)]
  have he : ∏ i ∈ Finset.univ.erase a, f' i = ∏ i ∈ Finset.univ.erase a, f i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [f, f', card_sourceFiber_cons, Ne.symm (Finset.ne_of_mem_erase hi)]
  rw [he]
  simp only [f, f', card_sourceFiber_cons, ite_eq_left, Nat.add_comm 1, Nat.factorial_succ]
  ac_rfl

/-- The sum of the labelled allocation weights, before dividing by the
ordered Taylor factorial, is the factorial times the number of weak
compositions among the available children (the proof of Lemma 5.33 [`lem:source-shell-summability`]). Repeated edges still count as distinct labels. -/
theorem sourceAllocation_sum_fiberFactorials (m r : ℕ) :
    (∑ owner : Fin m → Fin (r + 1),
      ∏ i : Fin (r + 1), (Fintype.card {j : Fin m // owner j = i}).factorial) =
      m.factorial * (m + r).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    let E : ((Fin m → Fin (r + 1)) × Fin (r + 1)) ≃ (Fin (m + 1) → Fin (r + 1)) :=
      { toFun := fun p => Fin.cons p.2 p.1
        invFun := fun f => (fun j => f j.succ, f 0)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => by funext j; exact Fin.cases (by simp) (fun k => by simp) j }
    calc
      _ = ∑ owner : Fin m → Fin (r + 1), ∑ a : Fin (r + 1),
          (Fintype.card {j : Fin m // owner j = a} + 1) *
            ∏ i : Fin (r + 1), (Fintype.card {j : Fin m // owner j = i}).factorial := by
        rw [← E.sum_comp, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun owner _ =>
          Finset.sum_congr rfl fun a _ => sourceFiber_factorial_cons a owner
      _ = (∑ owner : Fin m → Fin (r + 1),
          ∏ i : Fin (r + 1), (Fintype.card {j : Fin m // owner j = i}).factorial) * (m + r + 1) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro owner _
        rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_card_sourceFiber]
        simp [Nat.mul_comm, Nat.add_assoc]
      _ = (m + 1).factorial * (m + 1 + r).choose (m + 1) := by
        rw [ih, Nat.factorial_succ, show m + 1 + r = m + r + 1 by omega]
        calc
          _ = m.factorial * ((m + r + 1) * (m + r).choose m) := by ac_rfl
          _ = _ := by rw [Nat.add_one_mul_choose_eq]; ac_rfl

/-- The labelled allocations into a specified set of children cost at
most one binomial coefficient after Taylor normalization. The bound is
exponential in the source order whenever the number of children is at
most the number of marks (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceAllocation_sum_normalizedFiberFactorials_le {I : Type*} [Fintype I] [DecidableEq I]
    (M : Finset I) (hM : M.Nonempty) (m : ℕ) :
    (∑ owner : (Finset.univ.filter (fun owner : Fin m → I =>
      ∀ i, i ∈ M ↔ ∃ j, owner j = i)),
      (∏ i, ((Fintype.card {j : Fin m // owner.val j = i}).factorial : ℝ)) / m.factorial) ≤
      (2 : ℝ) ^ (m + M.card - 1) := by
  let S := Finset.univ.filter (fun owner : Fin m → I => ∀ i, i ∈ M ↔ ∃ j, owner j = i)
  let w := fun (owner : Fin m → M) =>
    (∏ i : M, ((Fintype.card {j : Fin m // owner j = i}).factorial : ℝ)) / m.factorial
  let inject (owner : S) (j : Fin m) : M :=
    ⟨owner.val j, ((Finset.mem_filter.mp owner.property).2 (owner.val j)).mpr ⟨j, rfl⟩⟩
  have hinj : Function.Injective inject := by
    intro a b h
    exact Subtype.ext (funext fun j => congrArg (fun f : Fin m → M => (f j).val) h)
  have hprod (owner : S) :
      (∏ i : I, ((Fintype.card {j : Fin m // owner.val j = i}).factorial : ℝ)) =
        ∏ i : M, ((Fintype.card {j : Fin m // inject owner j = i}).factorial : ℝ) := by
    let p (i : I) : ℝ := (Fintype.card {j : Fin m // owner.val j = i}).factorial
    change (∏ i, p i) = _
    refine (Finset.prod_subset (Finset.subset_univ M) ?_).symm.trans
      ((Finset.prod_coe_sort M p).symm.trans ?_)
    · intro i _ hi
      have hz : IsEmpty {j : Fin m // owner.val j = i} :=
        ⟨fun j => hi (((Finset.mem_filter.mp owner.property).2 i).mpr ⟨j.val, j.property⟩)⟩
      simp [p]
    · apply Finset.prod_congr rfl
      intro i _
      have he : Fintype.card {j : Fin m // owner.val j = i.val} =
          Fintype.card {j : Fin m // inject owner j = i} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun j => by
          constructor
          · intro hj
            exact Subtype.ext hj
          · exact congrArg Subtype.val)
      simp only [p, he]
  change (∑ owner : S, _) ≤ _
  have hsub : (∑ owner : S, w (inject owner)) ≤ ∑ owner, w owner := by
    rw [← Finset.sum_image hinj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => by positivity)
  refine (Finset.sum_congr rfl fun owner _ => by rw [hprod]).le.trans (hsub.trans ?_)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hM)
  let E : M ≃ Fin (r + 1) := (Fintype.equivFin M).trans (finCongr
    ((Fintype.card_coe M).trans hr))
  let A := Equiv.arrowCongr (Equiv.refl (Fin m)) E
  let w' (owner : Fin m → Fin (r + 1)) :=
    (∏ i : Fin (r + 1), ((Fintype.card {j : Fin m // owner j = i}).factorial : ℝ)) / m.factorial
  have he (owner : Fin m → M) : w owner = w' (A owner) := by
    apply congrArg (fun x : ℝ => x / (m.factorial : ℝ))
    apply Fintype.prod_equiv E
    intro i
    have hc : Fintype.card {j : Fin m // owner j = i} =
        Fintype.card {j : Fin m // A owner j = E i} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun j => by
        change owner j = i ↔ E (owner j) = E i
        exact E.injective.eq_iff.symm)
    rw [hc]
  simp_rw [he]
  rw [A.sum_comp]
  dsimp only [w']
  rw [← Finset.sum_div]
  simp_rw [← Nat.cast_prod]
  rw [← Nat.cast_sum, sourceAllocation_sum_fiberFactorials, Nat.cast_mul]
  have hnf : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hnf, hr, show m + (r + 1) - 1 = m + r by omega]
  exact_mod_cast Nat.choose_le_two_pow (m + r) m

end TiltedIsing.Impl.RG

end
