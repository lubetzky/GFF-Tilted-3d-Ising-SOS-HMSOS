-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusCycleWard
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Retained momentum conservation on a cyclic word

Cutting at the anchor leaves a single free antiperiodic label. All other
labels are its shifts by the partial sums of the periodic transfers.
The last copy of the anchor imposes the closing equation. -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- A labelled cyclic word has the prescribed transfer on each edge
and ends at a second copy of its first label. -/
@[expose] def ReferenceDensityFourierLoopLabels {G : Type*} [AddCommGroup G]
    (q : ℕ) (p : ℕ → G) :=
  {k : Fin (q + 1) → G // (∀ i : Fin q, k i.succ = k i.castSucc + p i.val) ∧
    k (Fin.last q) = k 0}

/-- Closing the cycle forces the total periodic transfer to vanish,
independently of the original antiperiodic starting label. -/
theorem referenceDensityFourierLoopLabels_sum_eq_zero
    {G : Type*} [AddCommGroup G] {q : ℕ} {p : ℕ → G}
    (k : ReferenceDensityFourierLoopLabels q p) :
    (∑ i ∈ Finset.range q, p i) = 0 := by
  have hk (i : Fin (q + 1)) : k.val i = k.val 0 + ∑ j ∈ Finset.range i.val, p j := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [k.property.1 i, ih, Fin.val_succ, Finset.sum_range_succ, add_assoc] <;> rfl
  have he := hk (Fin.last q)
  simpa [k.property.2] using he.symm

/-- At zero total transfer the exact labels of a cycle are in bijection
with its one free loop label. The inverse uses the successive partial sums.
This remains valid for a zero-transfer cycle with repeated momentum labels. -/
@[expose] def referenceDensityFourierLoopLabelEquiv
    {G : Type*} [AddCommGroup G] (q : ℕ) (p : ℕ → G)
    (hp : (∑ i ∈ Finset.range q, p i) = 0) :
    ReferenceDensityFourierLoopLabels q p ≃ G where
  toFun k := k.val 0
  invFun k := ⟨fun i => k + ∑ j ∈ Finset.range i.val, p j, by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ, add_assoc]
    · simp [hp]⟩
  left_inv k := by
    apply Subtype.ext
    funext i
    change k.val 0 + (∑ j ∈ Finset.range i.val, p j) = k.val i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [k.property.1 i, Fin.val_succ, Finset.sum_range_succ, ← add_assoc, ← ih] <;> rfl
  right_inv k := by simp

/-- The cutoff Wick loop sum in constrained labels is the single
shifted antiperiodic loop sum. The raw cutoff multiplier vanishes on
labels outside the retained set, so the unrestricted integer sum
uses the same cutoff weight. -/
theorem referenceDensityFourierLoopLabels_sum_eq_singleLoop
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (q : ℕ) (p : ℕ → ℤ × ℤ)
    (hp : (∑ i ∈ Finset.range q, p i) = 0) :
    (∑' k : ReferenceDensityFourierLoopLabels q p, ∏ i : Fin q,
      referenceDensityRawPropagatorMultiplier L hL N ω (k.val i.castSucc)) =
      ∑' k : ℤ × ℤ, ∏ i : Fin q,
        referenceDensityRawPropagatorMultiplier L hL N ω
          (k + ∑ j ∈ Finset.range i.val, p j) := by
  exact (referenceDensityFourierLoopLabelEquiv q p hp).symm.tsum_eq _ |>.symm

private theorem summable_interaction_product {A : Type*} (v : A → ℂ)
    (hv : Summable (fun p => ‖v p‖)) (r : ℕ) :
    Summable (fun p : Fin r → A => ∏ i, ‖v (p i)‖) := by
  induction r with
  | zero => exact Summable.of_finite
  | succ r ih =>
    let e := Fin.consEquiv (fun _ : Fin (r+1) => A)
    apply e.summable_iff.mp
    have h₁ : Summable (fun p => ‖‖v p‖‖) := by simpa using hv
    have h₂ : Summable (fun p : Fin r → A => ‖∏ i, ‖v (p i)‖‖) := by
      simpa only [Real.norm_of_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _))] using ih
    have h := summable_mul_of_summable_norm h₁ h₂
    simpa only [Function.comp_def, e, Fin.consEquiv, Equiv.coe_fn_mk,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using h

/-- For fixed volume and interaction order the Fourier transfers may be
summed after taking the ultraviolet limit. The interaction multiplier is
absolutely summable and the diagram bound is uniform over its transfers. -/
theorem referenceDensityTransferSum_tendsto_of_uniformBound {A : Type*} (r : ℕ)
    (v : A → ℂ) (hv : Summable (fun p => ‖v p‖))
    (F : ℕ → (Fin r → A) → ℂ) (f : (Fin r → A) → ℂ)
    (C : ℝ) (hC : ∀ N p, ‖F N p‖ ≤ C)
    (hf : ∀ p, Tendsto (fun N => F N p) atTop (𝓝 (f p))) :
    Tendsto (fun N => ∑' p : Fin r → A, (∏ i, v (p i)) * F N p) atTop
      (𝓝 (∑' p : Fin r → A, (∏ i, v (p i)) * f p)) := by
  apply tendsto_tsum_of_dominated_convergence ((summable_interaction_product v hv r).mul_right C)
  · intro p
    exact (hf p).const_mul _
  · exact Filter.Eventually.of_forall fun N p => by
      rw [norm_mul, norm_prod]
      exact mul_le_mul_of_nonneg_left (hC N p)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end TiltedIsing.Impl.RG
