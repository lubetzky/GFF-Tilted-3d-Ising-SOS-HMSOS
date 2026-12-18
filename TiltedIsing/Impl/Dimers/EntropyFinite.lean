-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.ShannonEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-!
# Finite Shannon entropy in natural logarithms

Finite probability vectors and the entropy inequalities used in
the proof of Lemma 5.3 [`lem:entropy-patch`]. Zero-probability atoms contribute zero.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open scoped BigOperators

/-- Nonnegative masses of total mass one. -/
@[expose] def IsFiniteProbability {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

theorem IsFiniteProbability.le_one {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : IsFiniteProbability p) (a : α) : p a ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun b _ => hp.1 b) (Finset.mem_univ a)

theorem shannonEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : IsFiniteProbability p) : 0 ≤ shannonEntropy p := by
  exact Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (hp.1 a) (hp.le_one a)

/-- The elementary Gibbs inequality, with the zero-mass case included. -/
theorem negMulLog_le_crossEntropy (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hzero : b = 0 → a = 0) :
    Real.negMulLog a ≤ -a * Real.log b + b - a := by
  by_cases hz : a = 0
  · simp [hz, hb]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  have hb' : 0 < b := lt_of_le_of_ne hb (fun h => hz (hzero h.symm))
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb' ha')) ha
  rw [Real.log_div hb'.ne' ha'.ne'] at h
  have hab : a * (b / a - 1) = b - a := by field_simp
  rw [hab] at h
  dsimp [Real.negMulLog]
  nlinarith

/-- Gibbs inequality for two finite probability vectors with compatible zero sets. -/
theorem shannonEntropy_le_crossEntropy {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsFiniteProbability p) (hq : IsFiniteProbability q)
    (hzero : ∀ a, q a = 0 → p a = 0) :
    shannonEntropy p ≤ ∑ a, -(p a) * Real.log (q a) := by
  have h := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset α)) =>
    negMulLog_le_crossEntropy (p a) (q a) (hp.1 a) (hq.1 a) (hzero a)
  simpa [shannonEntropy, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2, hq.2] using h

/-- The first marginal of a finite joint probability vector. -/
@[expose] noncomputable def entropyMarginalLeft {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (a : α) : ℝ := ∑ b, p (a, b)

/-- The second marginal of a finite joint probability vector. -/
@[expose] noncomputable def entropyMarginalRight {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (b : β) : ℝ := ∑ a, p (a, b)

theorem IsFiniteProbability.marginalLeft {α β : Type*} [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp : IsFiniteProbability p) :
    IsFiniteProbability (entropyMarginalLeft p) := by
  refine ⟨fun a => Finset.sum_nonneg fun b _ => hp.1 (a,b), ?_⟩
  simpa [entropyMarginalLeft, Fintype.sum_prod_type] using hp.2

theorem IsFiniteProbability.marginalRight {α β : Type*} [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp : IsFiniteProbability p) :
    IsFiniteProbability (entropyMarginalRight p) := by
  refine ⟨fun b => Finset.sum_nonneg fun a _ => hp.1 (a,b), ?_⟩
  unfold entropyMarginalRight
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact hp.2

/-- Entropy subadditivity for a pair, without any independence assumption. -/
theorem shannonEntropy_pair_le {α β : Type*} [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp : IsFiniteProbability p) :
    shannonEntropy p ≤ shannonEntropy (entropyMarginalLeft p) +
      shannonEntropy (entropyMarginalRight p) := by
  classical
  let a := entropyMarginalLeft p
  let b := entropyMarginalRight p
  have ha := hp.marginalLeft
  have hb := hp.marginalRight
  have hpa (i : α) (j : β) : p (i,j) ≤ a i :=
    Finset.single_le_sum (fun j _ => hp.1 (i,j)) (Finset.mem_univ j)
  have hpb (i : α) (j : β) : p (i,j) ≤ b j :=
    Finset.single_le_sum (fun i _ => hp.1 (i,j)) (Finset.mem_univ i)
  have hq : IsFiniteProbability (fun z : α × β => a z.1 * b z.2) := by
    refine ⟨fun z => mul_nonneg (ha.1 _) (hb.1 _), ?_⟩
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    exact (congrArg₂ (· * ·) ha.2 hb.2).trans (one_mul 1)
  have hz : ∀ z : α × β, a z.1 * b z.2 = 0 → p z = 0 := by
    rintro ⟨i,j⟩ h
    rcases mul_eq_zero.mp h with h | h
    · exact le_antisymm (by simpa [h] using hpa i j) (hp.1 _)
    · exact le_antisymm (by simpa [h] using hpb i j) (hp.1 _)
  refine (shannonEntropy_le_crossEntropy hp hq hz).trans_eq ?_
  have ht (i : α) (j : β) : -(p (i,j)) * Real.log (a i * b j) =
      -(p (i,j)) * Real.log (a i) + -(p (i,j)) * Real.log (b j) := by
    by_cases h : p (i,j) = 0
    · simp [h]
    · have hai : a i ≠ 0 := fun h0 => h (le_antisymm (by simpa [h0] using hpa i j) (hp.1 _))
      have hbj : b j ≠ 0 := fun h0 => h (le_antisymm (by simpa [h0] using hpb i j) (hp.1 _))
      rw [Real.log_mul hai hbj]
      ring
  simp only [Fintype.sum_prod_type, ht, Finset.sum_add_distrib]
  unfold shannonEntropy
  congr 1
  · simp only [← Finset.sum_mul, Finset.sum_neg_distrib, Real.negMulLog]
    rfl
  · rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, Finset.sum_neg_distrib, Real.negMulLog]
    rfl

/-- Entropy is bounded by the logarithm of the number of possible records. -/
theorem shannonEntropy_le_log_card {α : Type*} [Fintype α] [Nonempty α]
    {p : α → ℝ} (hp : IsFiniteProbability p) :
    shannonEntropy p ≤ Real.log (Fintype.card α) := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hq : IsFiniteProbability (fun _ : α => (Fintype.card α : ℝ)⁻¹) := by
    refine ⟨fun _ => (inv_pos.mpr hc).le, ?_⟩
    simp [hc.ne']
  have h := shannonEntropy_le_crossEntropy hp hq
    (fun _ hz => (inv_ne_zero hc.ne' hz).elim)
  simpa only [Real.log_inv, mul_neg, neg_mul, neg_neg, ← Finset.sum_mul, hp.2, one_mul] using h

/-- Push a finite law through a deterministic recording map. -/
@[expose] noncomputable def entropyPush {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) (b : β) : ℝ :=
  by
    classical
    exact ∑ a, if f a = b then p a else 0

theorem IsFiniteProbability.push {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} (hp : IsFiniteProbability p) (f : α → β) :
    IsFiniteProbability (entropyPush p f) := by
  classical
  refine ⟨fun b => Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact hp.1 a
    · exact le_rfl, ?_⟩
  unfold entropyPush
  rw [Finset.sum_comm]
  simpa using hp.2

/-- A deterministic recording cannot increase Shannon entropy. -/
theorem shannonEntropy_push_le {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} (hp : IsFiniteProbability p) (f : α → β) :
    shannonEntropy (entropyPush p f) ≤ shannonEntropy p := by
  classical
  let q := entropyPush p f
  have hpa (a : α) : p a ≤ q (f a) := by
    unfold q entropyPush
    have hnn (b : α) (_ : b ∈ (Finset.univ : Finset α)) :
        0 ≤ (if f b = f a then p b else 0) := by
      split_ifs
      · exact hp.1 b
      · exact le_rfl
    have hs := Finset.single_le_sum hnn (Finset.mem_univ a)
    simpa only [ite_true] using hs

  have he : shannonEntropy q = ∑ a, -(p a) * Real.log (q (f a)) := by
    unfold shannonEntropy
    simp only [Real.negMulLog, q, entropyPush, ← Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp only [ite_mul, neg_ite, neg_zero, zero_mul]
    simp
  rw [he]
  apply Finset.sum_le_sum
  intro a _
  by_cases hz : p a = 0
  · simp [hz]
  have hp' : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm hz)
  have hq' : 0 < q (f a) := hp'.trans_le (hpa a)
  exact mul_le_mul_of_nonpos_left (Real.log_le_log hp' (hpa a)) (neg_nonpos.mpr (hp.1 a))

/-- Reindexing atoms through a bijection preserves Shannon entropy. -/
theorem shannonEntropy_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → ℝ) : shannonEntropy (p ∘ e) = shannonEntropy p := by
  exact Equiv.sum_comp e (fun b => Real.negMulLog (p b))

/-- Conditional entropy as the difference of joint and marginal entropy, in nats
(the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
@[expose] noncomputable def conditionalShannonEntropy {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) : ℝ :=
  shannonEntropy p - shannonEntropy (entropyMarginalRight p)

end TiltedIsing.Impl.Dimers

end
