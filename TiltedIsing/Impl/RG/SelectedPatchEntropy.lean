-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyRandom
import Mathlib.Tactic

/-! # Variational boundary selection for entropy patches

See the proof of Lemma 5.3 [`lem:entropy-patch`]: the required lower bound on the mean log partition
function follows from Gibbs' inequality for any interior law. It does
not require an additional conditional Gibbs premise. Zero-mass boundary
values and zero-weight fillings are retained in the finite carriers.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Dimers

/-- The second marginal of the actual finite joint record law is the
law of the second record. Kept polymorphic to avoid expanding large
finite function carriers when applying the entropy selection theorem. -/
theorem selectedPatch_record_marginalRight {Ω α β : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y) :
    entropyMarginalRight (finiteRecordLaw μ (fun x => (X x,Y x))) =
      finiteRecordLaw μ Y := by
  classical
  have h := finiteRecordLaw_comp μ (fun x => (X x,Y x)) (hX.prodMk hY) Prod.snd
  funext b
  simpa [entropyPush, entropyMarginalRight, Fintype.sum_prod_type,
    Function.comp_def, Fintype.sum_ite_eq'] using (congrFun h b).symm

/-- Sum a nonnegative-weight filling list over its compatible subtype. -/
theorem selectedPatch_sum_subtype {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (W : α → ℝ) :
    (∑ a, if P a then W a else 0) = ∑ a : {a // P a}, W a.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The variational entropy bound for a finite nonnegative weight vector.
Zero weights are allowed exactly on zero-probability atoms. -/
theorem selectedPatch_entropy_weight_bound {α : Type*} [Fintype α]
    (p W : α → ℝ) (hp : IsFiniteProbability p)
    (hW : ∀ a, 0 ≤ W a) (hz : ∀ a, W a = 0 → p a = 0) :
    shannonEntropy p + ∑ a, p a * Real.log (W a) ≤ Real.log (∑ a, W a) := by
  classical
  have hex : ∃ a, 0 < p a := by
    by_contra h
    push_neg at h
    have : ∑ a, p a = 0 := Finset.sum_eq_zero fun a _ => le_antisymm (h a) (hp.1 a)
    linarith [hp.2]
  obtain ⟨a, ha⟩ := hex
  have hWa : 0 < W a := lt_of_le_of_ne (hW a) (fun he => ha.ne' (hz a he.symm))
  have hZ : 0 < ∑ a, W a := hWa.trans_le
    (Finset.single_le_sum (fun a _ => hW a) (Finset.mem_univ a))
  let q := fun a => W a / ∑ a, W a
  have hq : IsFiniteProbability q := by
    refine ⟨fun a => div_nonneg (hW a) hZ.le, ?_⟩
    simp [q, ← Finset.sum_div, hZ.ne']
  have h := shannonEntropy_le_crossEntropy hp hq (fun a he => hz a
    ((div_eq_zero_iff).mp he |>.resolve_right hZ.ne'))
  have he (a : α) : -(p a) * Real.log (q a) =
      p a * Real.log (∑ a, W a) - p a * Real.log (W a) := by
    by_cases ha : p a = 0
    · simp [ha]
    · have hn : W a ≠ 0 := fun h => ha (hz a h)
      dsimp only [q]
      rw [Real.log_div hn hZ.ne']
      ring
  simp only [he, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul] at h
  linarith

/-- A boundary value of positive marginal mass has a large filling
partition function. The joint law need not itself be Gibbs. This is
the finite selection principle used in the proof of Lemma 5.3 [`lem:entropy-patch`]. -/
theorem selectedPatch_exists_boundary_of_entropy {α β : Type*}
    [Fintype α] [Fintype β] (p W : α × β → ℝ)
    (hp : IsFiniteProbability p) (hW : ∀ z, 0 ≤ W z)
    (hz : ∀ z, W z = 0 → p z = 0) :
    ∃ b, 0 < entropyMarginalRight p b ∧
      conditionalShannonEntropy p + ∑ z, p z * Real.log (W z) ≤
        Real.log (∑ a, W (a,b)) := by
  classical
  let r := entropyMarginalRight p
  let Z := fun b => ∑ a, W (a,b)
  have hr : IsFiniteProbability r := hp.marginalRight
  have hp_le (a : α) (b : β) : p (a,b) ≤ r b :=
    Finset.single_le_sum (fun a _ => hp.1 (a,b)) (Finset.mem_univ a)
  have hZ (b : β) (hb : r b ≠ 0) : 0 < Z b := by
    have hrb : 0 < r b := lt_of_le_of_ne (hr.1 b) (Ne.symm hb)
    have hex : ∃ a, 0 < p (a,b) := by
      by_contra h
      push_neg at h
      have he : r b = 0 := Finset.sum_eq_zero fun a _ =>
        le_antisymm (h a) (hp.1 (a,b))
      exact hb he
    obtain ⟨a, ha⟩ := hex
    have hWa : 0 < W (a,b) := lt_of_le_of_ne (hW (a,b))
      (fun he => ha.ne' (hz (a,b) he.symm))
    exact hWa.trans_le (Finset.single_le_sum (fun a _ => hW (a,b)) (Finset.mem_univ a))
  let q : α × β → ℝ := fun z => r z.2 * (W z / Z z.2)
  have hqsum (b : β) : ∑ a, q (a,b) = r b := by
    by_cases hb : r b = 0
    · simp [q, hb]
    · simp only [q, ← Finset.mul_sum, ← Finset.sum_div]
      rw [show (∑ a, W (a,b)) = Z b from rfl, div_self (hZ b hb).ne', mul_one]
  have hq : IsFiniteProbability q := by
    refine ⟨fun z => mul_nonneg (hr.1 z.2)
      (div_nonneg (hW z) (Finset.sum_nonneg fun a _ => hW (a,z.2))), ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [hqsum] using hr.2
  have hqzero : ∀ z, q z = 0 → p z = 0 := by
    rintro ⟨a,b⟩ h
    rcases mul_eq_zero.mp h with he | he
    · exact le_antisymm (by simpa [he] using hp_le a b) (hp.1 (a,b))
    · rcases div_eq_zero_iff.mp he with he | he
      · exact hz (a,b) he
      · by_cases hb : r b = 0
        · exact le_antisymm (by simpa [hb] using hp_le a b) (hp.1 (a,b))
        · exact ((hZ b hb).ne' he).elim
  have h := shannonEntropy_le_crossEntropy hp hq hqzero
  have hterm (z : α × β) : -(p z) * Real.log (q z) =
      -(p z) * Real.log (r z.2) - p z * Real.log (W z) +
        p z * Real.log (Z z.2) := by
    by_cases he : p z = 0
    · simp [he]
    have hrz : r z.2 ≠ 0 := fun hh => he
      (le_antisymm (by simpa [hh] using hp_le z.1 z.2) (hp.1 z))
    have hwz : W z ≠ 0 := fun hh => he (hz z hh)
    dsimp only [q]
    rw [Real.log_mul hrz (div_ne_zero hwz (hZ z.2 hrz).ne'),
      Real.log_div hwz (hZ z.2 hrz).ne']
    ring
  have hmean (f : β → ℝ) : ∑ z, p z * f z.2 = ∑ b, r b * f b := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rfl
  have hmarg : (∑ z, -(p z) * Real.log (r z.2)) = shannonEntropy r := by
    calc
      _ = -(∑ z, p z * Real.log (r z.2)) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
      _ = -(∑ b, r b * Real.log (r b)) := congrArg Neg.neg (hmean (fun b => Real.log (r b)))
      _ = shannonEntropy r := by simp [shannonEntropy, Real.negMulLog, Finset.sum_neg_distrib]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmarg] at h
  rw [hmean (fun b => Real.log (Z b))] at h
  have havg : conditionalShannonEntropy p + (∑ z, p z * Real.log (W z)) ≤
      ∑ b, r b * Real.log (Z b) := by
    unfold conditionalShannonEntropy
    change shannonEntropy p - shannonEntropy r + _ ≤ _
    linarith
  by_contra hn
  push_neg at hn
  have hex : ∃ b, 0 < r b := by
    by_contra hn
    push_neg at hn
    have : ∑ b, r b = 0 := Finset.sum_eq_zero fun b _ => le_antisymm (hn b) (hr.1 b)
    linarith [hr.2]
  obtain ⟨b, hb⟩ := hex
  let A := conditionalShannonEntropy p + ∑ z, p z * Real.log (W z)
  have hlt : (∑ b, r b * Real.log (Z b)) < ∑ b, r b * A := by
    apply Finset.sum_lt_sum
    · intro b _
      by_cases hb : r b = 0
      · simp [hb]
      · exact (mul_lt_mul_of_pos_left (hn b (lt_of_le_of_ne (hr.1 b) (Ne.symm hb)))
          (lt_of_le_of_ne (hr.1 b) (Ne.symm hb))).le
    · exact ⟨b, Finset.mem_univ b, mul_lt_mul_of_pos_left (hn b hb) hb⟩
  rw [← Finset.sum_mul, hr.2, one_mul] at hlt
  exact (not_lt_of_ge havg) hlt

end TiltedIsing.Impl.RG
