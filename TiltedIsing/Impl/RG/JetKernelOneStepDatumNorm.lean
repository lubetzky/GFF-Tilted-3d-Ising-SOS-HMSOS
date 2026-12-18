-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-!
# Actual signed datum norms from complete positive spatial sums

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. This module closes the
external/internal Fubini step for the actual signed normalized operator.
The external weight may vanish. In that case no unweighted convergence
of that fiber is required or inferred.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Factorial-normalized weighted mass of one selected output sector.
The weight includes the jet factors. The separate nonnegative `factor`
includes the dimension, field normalization and cumulant symmetry factor.
The pinned position is an actual retained occurrence. -/
@[expose] noncomputable def jetKernelOneStepDatumNorm
    {L X : Type*} [Zero X] {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (pin : Fin n) (factor : ℝ) : ℝ :=
  ∑' u : (Fin n → L) × {x : Fin n → X // x pin = 0},
    factor * weight u.1 u.2.val *
      (‖jetKernelOneStepNormalizedContraction a g K u.1 u.2.val‖ /
        (n.factorial : ℝ))

/-- The assumptions are the actual complete-word evenness,
full Gram representation and row bounds, nonnegative external weight and
normalization, and summability of the COMPLETE positive spatial integrand.
The conclusions prove summability of the actual weighted signed output
and bound its norm by that complete positive sum with exactly the input
factorials. No convergence or norm bound for the output is assumed.
All labels, positions, jets and signs are those of the actual contraction. -/
theorem jetKernelOneStep_datum_norm_le_complete
    {L X H : Type*} [Zero X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (A B : L × X → H) (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ m, ‖B m‖ ≤ R)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw : ∀ α x, 0 ≤ weight α x) (pin : Fin n)
    (factor : ℝ) (hf : 0 ≤ factor)
    (hs : Summable (fun y : {y : Fin (q + q + n) → L × X //
      (y (Fin.natAdd (q + q) pin)).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g K R weight y.val)) :
    Summable (fun u : (Fin n → L) × {x : Fin n → X // x pin = 0} =>
      factor * weight u.1 u.2.val *
        (‖jetKernelOneStepNormalizedContraction a g K u.1 u.2.val‖ /
          (n.factorial : ℝ))) ∧
    jetKernelOneStepDatumNorm a g K weight pin factor ≤
      (factor / ∏ i, ((a.words i).length.factorial : ℝ)) *
        ∑' y : {y : Fin (q + q + n) → L × X //
          (y (Fin.natAdd (q + q) pin)).2 = 0},
          jetKernelOneStepCompleteMajorant a g K R weight y.val := by
  let U := (Fin n → L) × {x : Fin n → X // x pin = 0}
  let P : U → ℝ := fun u => ∑' z,
    weight u.1 u.2.val * jetKernelOneStepKernelMajorant a g K R u.1 u.2.val z
  have hsplit := jetKernelOneStep_complete_majorant_external_sum a g K R weight pin hs
  have hfull : Summable (fun u : (Fin n → L) ×
      {x : Fin n → X // x pin = 0} × (Fin (q + q) → L × X) =>
      weight u.1 u.2.1.val *
        jetKernelOneStepKernelMajorant a g K R u.1 u.2.1.val u.2.2) := by
    have hh := (jetKernelOneStepExternalEquiv (L := L) (X := X) (q := q) pin).summable_iff.mpr hs
    simpa only [Function.comp_def, jetKernelOneStepExternalEquiv, Equiv.coe_fn_mk,
      jetKernelOneStepCompleteMajorant_occurrences] using hh
  have hPs : Summable P := by
    apply (summable_prod_of_nonneg (fun u => ?_)).mpr
    · exact ⟨fun α => (hfull.prod_factor α).prod, hsplit.2.1⟩
    · exact tsum_nonneg (fun z => mul_nonneg (hw _ _)
        (by unfold jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant; positivity))
  let D : ℝ := ∏ i, ((a.words i).length.factorial : ℝ)
  have hD : 0 < D := Finset.prod_pos (fun _ _ => by positivity)
  have hpoint (u : U) :
      factor * weight u.1 u.2.val *
        (‖jetKernelOneStepNormalizedContraction a g K u.1 u.2.val‖ /
          (n.factorial : ℝ)) ≤ (factor / D) * P u := by
    by_cases hz : weight u.1 u.2.val = 0
    · simp [P, hz]
    have hm : Summable (jetKernelOneStepKernelMajorant a g K R u.1 u.2.val) :=
      (summable_mul_left_iff hz).mp (hsplit.1 u.1 u.2)
    have hb := jetKernelOneStepNormalizedContraction_le_majorant_of_summable
      a heven g A B R hR hg hA hB K u.1 u.2.val hm
    apply (mul_le_mul_of_nonneg_left hb (mul_nonneg hf (hw _ _))).trans_eq
    dsimp [P, D]
    rw [tsum_mul_left]
    ring
  have hmajor := hPs.mul_left (factor / D)
  have hout := hmajor.of_nonneg_of_le (fun u =>
    mul_nonneg (mul_nonneg hf (hw _ _))
      (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))) hpoint
  refine ⟨hout, (hout.tsum_le_tsum hpoint hmajor).trans_eq ?_⟩
  rw [tsum_mul_left]
  congr 1
  change (∑' u : U, P u) = _
  rw [hPs.tsum_prod]
  exact hsplit.2.2.symm

end TiltedIsing.Impl.RG
