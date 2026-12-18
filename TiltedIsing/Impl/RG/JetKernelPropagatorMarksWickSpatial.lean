-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickHistory
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksEnvelope
import Mathlib.Tactic

/-! # Positive forest and spatial sum for a marked datum

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The input positions are pinned at the same retained
occurrence. The forest integral is inside the sum over
all compatible histories. No cancellation between marks is used.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG

/-- A complete configuration contributes its weighted product of input
activities times the positive interpolation integrals for every history. -/
@[expose] noncomputable def jetWickCompleteAbsoluteMarks
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g dg : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (N : ℕ) (y : Fin (q + q + n) → L × X) : ℝ≥0∞ :=
  let z := fun i : Fin (q + q) => y (Fin.castAdd n i)
  let C := jetKernelOneStepCovariance g z
  let dC := jetKernelOneStepCovariance dg z
  ENNReal.ofReal (weight (fun i => (y (Fin.natAdd (q + q) i)).1)
      (fun i => (y (Fin.natAdd (q + q) i)).2) * ‖jetKernelOneStepInputProduct a K y‖) *
    ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
      ∫⁻ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        ENNReal.ofReal ((4 / 5 : ℝ)^N *
          jetWickHistoryAbsoluteMarks h.1.val a.blackVertex a.whiteVertex C dC t h.2.val)

/-- A degree reserve factors out of the actual forest integrals. -/
theorem jetWickCompleteAbsoluteMarks_factor
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g dg : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (N : ℕ) (y : Fin (q + q + n) → L × X) :
    jetWickCompleteAbsoluteMarks a g dg K weight N y =
      ENNReal.ofReal ((4 / 5 : ℝ)^N) * jetWickCompleteAbsoluteMarks a g dg K weight 0 y := by
  unfold jetWickCompleteAbsoluteMarks
  simp only [pow_zero, one_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ (4 / 5 : ℝ)^N),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← Finset.mul_sum, mul_left_comm]

/-- The degree-reserved spatial integrand is dominated by the complete
unmarked spatial majorant for a common line envelope. -/
theorem jetWickCompleteAbsoluteMarks_le
    {L X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g dg E : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw : ∀ α x, 0 ≤ weight α x)
    (A B : L × X → H) (d : ℝ) (hd : 0 ≤ d)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (hE : ∀ l m, ‖g l m‖ ≤ ‖E l m‖)
    (hdE : ∀ l m, ‖dg l m‖ ≤ d * ‖E l m‖)
    (hdg : ∀ l m, ‖dg l m‖ ≤ d) {N : ℕ} (hN : q ≤ N)
    (y : Fin (q + q + n) → L × X) :
    jetWickCompleteAbsoluteMarks a g dg K weight N y ≤
      ENNReal.ofReal (250 * d) *
        ENNReal.ofReal (jetKernelOneStepCompleteMajorant a E K 1 weight y) := by
  let z := fun i : Fin (q + q) => y (Fin.castAdd n i)
  let cov := jetKernelOneStepCovariance E z
  have hh (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
    jetWickHistoryAbsoluteMarks_integral_le h.1.val a.blackVertex a.whiteVertex
      (jetKernelOneStepCovariance g z) (jetKernelOneStepCovariance dg z) cov h.2.val
      (fun i => A (z (Fin.castAdd q i))) (fun j => B (z (Fin.natAdd q j))) d hd
      (fun _ _ => hg _ _) (fun _ => hA _) (fun _ => hB _) (fun _ _ => hE _ _)
      (fun _ _ => hdE _ _) (fun _ _ => hdg _ _) hN
  unfold jetWickCompleteAbsoluteMarks jetKernelOneStepCompleteMajorant
  rw [jetKernelOneStep_majorant_eq_history_sum]
  simp only [one_pow, mul_one]
  rw [ENNReal.ofReal_mul (mul_nonneg (hw _ _) (norm_nonneg _)), mul_left_comm]
  apply mul_le_mul_right
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => (hh h).trans_eq ?_
  exact ENNReal.ofReal_mul (by positivity)

end TiltedIsing.Impl.RG
