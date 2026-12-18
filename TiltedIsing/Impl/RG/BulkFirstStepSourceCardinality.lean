-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepLocalSeries
import Mathlib.Tactic

/-! # Separating volume and source cardinality

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Interaction roots cost the input volume. Free-source
roots cost the number of source edges, irrespective of their positions.
All labelled trees and their exact rooted factorials remain in the sum.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Summing the local rooted activity of a finite family costs its
cardinality and its support size, rather than the ambient volume. -/
theorem firstBulkFiniteFamily_rootBudget_sum_le {Q X : Type*} [Fintype Q]
    (support : Q → Finset X) (activity : Q → ℝ≥0∞)
    (u : ℝ) (window : Finset X) (N : ℕ) (η : ℝ≥0∞)
    (hsize : ∀ q, (support q).card ≤ N)
    (hactivity : ∀ q, activity q *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support q) ≤ η) :
    (∑ x ∈ window, ∑' q, if x ∈ support q then activity q *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support q) else 0) ≤
      (Fintype.card Q : ℝ≥0∞)*N*η := by
  simp only [tsum_fintype]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ q : Q, (N : ℝ≥0∞)*η := by
      apply Finset.sum_le_sum
      intro q hq
      calc
        _ ≤ ∑ x ∈ support q, activity q *
            TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support q) := by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (by intro x hx; exact (Finset.mem_filter.mp hx).2)
            (fun _ _ _ => bot_le)
        _ ≤ (support q).card*η := by
          simpa only [Finset.sum_const,nsmul_eq_mul] using
            Finset.sum_le_sum (s := support q) (fun x _ => hactivity q)
        _ ≤ N*η := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize q) bot_le
    _ = _ := by simp [mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Full labelled-tree sum with independent volume and source-cardinality
costs. The geometric ratio uses the combined uniform activity, while
the prefactor keeps interaction and source roots separate. -/
theorem firstBulkPatternSeries_window_split_bound {P Q X : Type*}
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
    (window : Finset X) :
    (∑ x ∈ window, firstTreePatternSeries (Sum.elim support freeSupport)
      (Sum.elim activity freeActivity) k x) ≤
      ((window.card : ℝ≥0∞)*δinter + (Fintype.card Q : ℝ≥0∞)*N*η) /
        (1-4*(G*δ/ENNReal.ofReal u)) := by
  let Δ := fun x => ∑' p : P ⊕ Q,
    if x ∈ Sum.elim support freeSupport p then Sum.elim activity freeActivity p *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
        (Sum.elim support freeSupport p) else 0
  have hlocal (x : X) := firstBulkPatternSeries_localBudget_bound
    (Sum.elim support freeSupport) (Sum.elim activity freeActivity) k u hu G δ Δ
    hrow hbudget (fun _ => le_rfl) x
  calc
    _ ≤ ∑ x ∈ window, Δ x/(1-4*(G*δ/ENNReal.ofReal u)) :=
      Finset.sum_le_sum (fun x _ => hlocal x)
    _ = (∑ x ∈ window, Δ x)/(1-4*(G*δ/ENNReal.ofReal u)) := by
      simp only [div_eq_mul_inv,Finset.sum_mul]
    _ ≤ _ := by
      apply ENNReal.div_le_div_right
      simp only [Δ, Summable.tsum_sum ENNReal.summable ENNReal.summable,
        Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
      exact add_le_add (by
        simpa only [Finset.sum_const,nsmul_eq_mul] using
          Finset.sum_le_sum (s := window) (fun x _ => hinter x))
        (firstBulkFiniteFamily_rootBudget_sum_le freeSupport freeActivity u window N η hsize hfree)

end TiltedIsing.Impl.RG
