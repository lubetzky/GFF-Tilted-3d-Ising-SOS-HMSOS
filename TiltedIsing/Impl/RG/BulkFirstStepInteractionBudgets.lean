-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSourceCardinality
import Mathlib.Tactic

/-! # Independent interaction volume and source cardinality 

See the proof of Theorem 5.13 [`thm:bulk-first-step`]: only interaction supports are restricted to Ω.
The auxiliary summation window may contain every source endpoint; its
cardinality never enters the interaction-volume term.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Local tree budgets for the interaction-restricted family retain the
separate |Ω| and |F| costs, even if the source set lies outside Ω. -/
theorem firstBulkPatternSeries_interactionWindow_split_bound {P Q X : Type*}
    [Countable X] [Fintype Q]
    (support : P → Finset X) (freeSupport : Q → Finset X)
    (activity : P → ℝ≥0∞) (freeActivity : Q → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (u : ℝ) (hu : 0 < u)
    (G δ δinter η : ℝ≥0∞) (N : ℕ)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hbudget : ∀ x, (∑' p : P ⊕ Q,
      if x ∈ Sum.elim support freeSupport p then
        Sum.elim activity freeActivity p * TiltedIsing.Impl.rootedTreeExpWeight
          (ENNReal.ofReal u) (Sum.elim support freeSupport p) else 0) ≤ δ)
    (hinter : ∀ x, (∑' p, if x ∈ support p then activity p *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support p) else 0) ≤ δinter)
    (hsize : ∀ q, (freeSupport q).card ≤ N)
    (hfree : ∀ q, freeActivity q *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (freeSupport q) ≤ η)
    (window bounding : Finset X) :
    (∑ x ∈ bounding, firstTreePatternSeries (Sum.elim support freeSupport)
      (Sum.elim (fun p => if support p ⊆ window then activity p else 0) freeActivity) k x) ≤
      ((window.card : ℝ≥0∞)*δinter + (Fintype.card Q : ℝ≥0∞)*N*η) /
        (1-4*(G*δ/ENNReal.ofReal u)) := by
  let ai := fun p => if support p ⊆ window then activity p else 0
  let Δ := fun x => ∑' p : P ⊕ Q,
    if x ∈ Sum.elim support freeSupport p then Sum.elim ai freeActivity p *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
        (Sum.elim support freeSupport p) else 0
  have hai (p) : ai p ≤ activity p := by dsimp [ai]; split_ifs <;> simp
  have hb (x) : Δ x ≤ δ := by
    apply le_trans _ (hbudget x)
    apply ENNReal.tsum_le_tsum
    intro p
    split_ifs
    · apply mul_le_mul' _ le_rfl
      cases p with
      | inl p => exact hai p
      | inr q => exact le_rfl
    · exact le_rfl
  have hl (x) := firstBulkPatternSeries_localBudget_bound
    (Sum.elim support freeSupport) (Sum.elim ai freeActivity) k u hu G δ Δ
    hrow hb (fun _ => le_rfl) x
  have hi (x) : (∑' p, if x ∈ support p then ai p *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support p) else 0) ≤
      if x ∈ window then δinter else 0 := by
    by_cases hx : x ∈ window
    · rw [if_pos hx]
      apply le_trans _ (hinter x)
      apply ENNReal.tsum_le_tsum
      intro p
      split_ifs
      · exact mul_le_mul' (hai p) le_rfl
      · exact le_rfl
    · rw [if_neg hx]
      apply le_of_eq
      apply ENNReal.tsum_eq_zero.mpr
      intro p
      by_cases hp : x ∈ support p
      · have hn : ¬ support p ⊆ window := fun h => hx (h hp)
        simp [hp,ai,hn]
      · simp [hp]
  calc
    _ ≤ ∑ x ∈ bounding, Δ x/(1-4*(G*δ/ENNReal.ofReal u)) :=
      Finset.sum_le_sum (fun x _ => hl x)
    _ = (∑ x ∈ bounding, Δ x)/(1-4*(G*δ/ENNReal.ofReal u)) := by
      simp only [div_eq_mul_inv,Finset.sum_mul]
    _ ≤ _ := by
      apply ENNReal.div_le_div_right
      simp only [Δ, Summable.tsum_sum ENNReal.summable ENNReal.summable,
        Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
      apply add_le_add _
        (firstBulkFiniteFamily_rootBudget_sum_le freeSupport freeActivity u bounding N η hsize hfree)
      calc
        _ ≤ ∑ x ∈ bounding, if x ∈ window then δinter else 0 :=
          Finset.sum_le_sum (fun x _ => hi x)
        _ ≤ ∑ x ∈ window, δinter := by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (by intro x hx; exact (Finset.mem_filter.mp hx).2)
            (fun _ _ _ => bot_le)
        _ = _ := by simp [nsmul_eq_mul]

end TiltedIsing.Impl.RG
