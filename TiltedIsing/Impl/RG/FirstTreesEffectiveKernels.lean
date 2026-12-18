-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsGeometry
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # Effective kernels as sums of their complex cumulant coefficients

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The effective coefficient is a sum of the given
complex summands, separately on every external occurrence support.
Theorems below transfer an absolute rooted bound to this sum and
prove convergence of each nonconstant coefficient. They do not define
an effective coefficient to be a positive comparison weight.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Sum of the complex connected coefficients at a prescribed external
support. The index may contain the input order, input tuple, occurrence
choices and contraction data. -/
@[expose] noncomputable def firstTreeEffectiveKernel {I : Type*}
    (w : I → Finset FieldOccurrence → ℂ) (S : Finset FieldOccurrence) : ℂ :=
  ∑' i, w i S

/-- Absolute connected-coefficient bound implies the same anchored
norm bound for their actual complex sum, with the same positive spatial
and field-degree weights. -/
theorem firstTreeEffectiveKernel_norm_le_of_absolute_bound {I : Type*}
    (w : I → Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x}) (δ : ℝ≥0∞)
    (habs : ∀ x : FieldOccurrence,
      (∑' i, ∑' S : Finset FieldOccurrence,
        if x ∈ S then ENNReal.ofReal
          (‖w i S‖ * c.val^S.card * Real.exp (a.val*anchoredTreeLength S)) else 0) ≤ δ) :
    anchoredKernelNorm (firstTreeEffectiveKernel w) a c ≤ δ := by
  unfold anchoredKernelNorm
  apply iSup_le
  intro x
  apply le_trans _ (habs x)
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro S
  by_cases hx : x ∈ S
  · simp only [hx, ite_true]
    have hweight : 0 ≤ c.val^S.card * Real.exp (a.val*anchoredTreeLength S) :=
      mul_nonneg (pow_nonneg c.property.le _) (Real.exp_pos _).le
    simp_rw [mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.tsum_mul_right]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [firstTreeEffectiveKernel, ofReal_norm_eq_enorm] using
      (enorm_tsum_le_tsum_enorm (f := fun i => w i S))
  · simp only [hx, ite_false, tsum_zero, le_refl]

/-- The absolute rooted bound proves actual convergence of every
nonconstant coefficient, rather than relying on the default value of a
nonsummable `tsum`. Positivity of the support weight suffices. -/
theorem firstTreeEffectiveKernel_summable_of_absolute_bound {I : Type*}
    (w : I → Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (habs : ∀ x : FieldOccurrence,
      (∑' i, ∑' S : Finset FieldOccurrence,
        if x ∈ S then ENNReal.ofReal
          (‖w i S‖ * c.val^S.card * Real.exp (a.val*anchoredTreeLength S)) else 0) ≤ δ)
    (S : Finset FieldOccurrence) (hS : S.Nonempty) :
    Summable (fun i => ‖w i S‖) ∧ Summable (fun i => w i S) := by
  obtain ⟨x,hx⟩ := hS
  let q := c.val^S.card * Real.exp (a.val*anchoredTreeLength S)
  have hq : 0 < q := mul_pos (pow_pos c.property _) (Real.exp_pos _)
  have hbound : (∑' i, ENNReal.ofReal ‖w i S‖)*ENNReal.ofReal q ≤ δ := by
    rw [← ENNReal.tsum_mul_right]
    apply le_trans _ (habs x)
    apply ENNReal.tsum_le_tsum
    intro i
    have h := ENNReal.le_tsum (f := fun T : Finset FieldOccurrence =>
      if x ∈ T then ENNReal.ofReal
        (‖w i T‖*c.val^T.card*Real.exp (a.val*anchoredTreeLength T)) else 0) S
    simpa only [hx, ite_true, q, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _)] using h
  have hs : (∑' i, ENNReal.ofReal ‖w i S‖) ≠ ∞ := by
    intro ht
    have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
    rw [ht, ENNReal.top_mul hq0] at hbound
    exact hδ (top_le_iff.mp hbound)
  have hn : Summable (fun i => ‖w i S‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hs
  exact ⟨hn,hn.of_norm⟩

end TiltedIsing.Impl.RG
