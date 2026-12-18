-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceAnalytic
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMemory
import Mathlib.Tactic

/-! # Scalar feedback for the native restart (§5.7.1 [`sec:sharp-source-flow`]) -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem causalScalar_congr_quartic_prefix (D : AdaptedInfraredCutoffData)
    {l l' : ℕ → ℂ} (j : ℕ) (h : ∀ k ≤ j, l k = l' k) :
    ∀ k ≤ j+1, criticalComplexScalarHistory D l k = criticalComplexScalarHistory D l' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simp only [criticalComplexScalarHistory]
    | succ n =>
      rw [criticalComplexScalarHistory_succ_eq_prefix, criticalComplexScalarHistory_succ_eq_prefix]
      congr 1
      apply Prod.ext
      · funext t
        have ht : t.val ≤ n := Nat.le_of_lt_succ t.isLt
        exact h _ (by omega)
      · funext t
        exact ih t.val t.isLt (t.isLt.le.trans hk)

/-- A seed defect at the faster rate survives the causal scalar update
and its effect on the signed beta. The scalar comparison includes the
initial native ratio, while the prescribed beta already performs the
terminal normalization itself. Both variation bounds are on the
same quartic prefix. -/
theorem packet7C3Restart_causalDefect_le_of_seedForcing_and_ratioVariation
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (I : ℕ → ℂ) (J : ℕ)
    {a b A E : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hab : a < b) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hsmall : E * (1 - a / b)⁻¹ ≤ b / 2)
    (h₀ : ‖z 0‖ ≤ A)
    (hSeed : ∀ j ≤ J,
      ‖z (j+1) - criticalComplexPrefixScalar D j (fun k => l k, fun k => z k)‖ ≤ A * a^j ∧
      ‖I j - coefficientRgPrescribedReferencePrefixBeta D j (fun k => l k, fun k => z k)‖ ≤ A * a^j)
    (hVariation : ∀ j ≤ J,
      let u : Fin (j+1) → ℂ := fun k => z k
      let v : Fin (j+1) → ℂ := fun k => criticalComplexScalarHistory D l k
      let X := E * ∑ k : Fin (j+1), a^(j-k.val) * ‖u k - v k‖
      ‖criticalComplexPrefixScalar D j (fun k => l k, u) -
        criticalComplexPrefixScalar D j (fun k => l k, v)‖ ≤ X ∧
      ‖coefficientRgPrescribedReferencePrefixBeta D j (fun k => l k, u) -
        coefficientRgPrescribedReferencePrefixBeta D j (fun k => l k, v)‖ ≤ X) :
    ∀ j ≤ J,
      ‖z j - criticalComplexScalarHistory D l j‖ ≤ (2 * (A/a)) * b^j ∧
      ‖I j - coefficientRgComplexReferencePrefixBeta D j (fun k => l k.val)‖ ≤
        (A + (A/a)*b) * b^j := by
  let w := criticalComplexScalarHistory D l
  let d k := if k ≤ J+1 then ‖z k - w k‖ else 0
  have hd_eq k (hk : k ≤ J+1) : d k = ‖z k - w k‖ := ite_eq_left hk
  have hd_nonneg k : 0 ≤ d k := by
    dsimp only [d]
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hb : 0 < b := ha.trans hab
  let M := A/a
  have hAM : A ≤ M := (le_div_iff₀ ha).mpr (by nlinarith)
  have hM : 0 ≤ M := hA.trans hAM
  have hEq (j : ℕ) (hj : j ≤ J) : (∑ k : Fin (j+1), a^(j-k.val) * ‖z k - w k‖) =
      ∑ k ∈ Finset.range (j+1), a^(j-k) * d k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => a^(j-k) * d k)]
    exact Finset.sum_congr rfl fun k _ => by rw [hd_eq _ (k.isLt.le.trans (Nat.succ_le_succ hj))]
  have hstep (j : ℕ) (hj : j ≤ J) :
      d (j+1) ≤ A * a^j + E * ∑ k ∈ Finset.range (j+1), a^(j-k) * d k := by
    let S := criticalComplexPrefixScalar D j (fun k => l k, fun k => z k)
    have hS : w (j+1) = criticalComplexPrefixScalar D j (fun k => l k, fun k => w k) :=
      criticalComplexScalarHistory_succ_eq_prefix D l j
    have hV := (hVariation j hj).1
    change _ ≤ E * ∑ k : Fin (j+1), a^(j-k.val) * ‖z k - w k‖ at hV
    rw [hEq j hj] at hV
    calc
      d (j+1) = ‖z (j+1) - w (j+1)‖ := hd_eq _ (Nat.succ_le_succ hj)
      _ ≤ ‖z (j+1) - S‖ + ‖S - w (j+1)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add (hSeed j hj).1 (by rw [hS]; exact hV)
  have hrec (n : ℕ) :
      d n ≤ M * a^n + E * ∑ k ∈ Finset.range n, a^(n-1-k) * d k := by
    cases n with
    | zero =>
      simpa only [hd_eq 0 (Nat.zero_le _), w, criticalComplexScalarHistory, sub_zero, pow_zero, mul_one,
        Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] using h₀.trans hAM
    | succ j =>
      by_cases hj : j ≤ J
      · have hAj : A * a^j = M * a^(j+1) := by
          calc
            _ = (M*a)*a^j := by dsimp only [M]; rw [div_mul_cancel₀ _ ha.ne']
            _ = _ := by rw [pow_succ]; ring
        exact (hstep j hj).trans_eq (congrArg (· + _) hAj)
      · rw [show d (j+1) = 0 from ite_eq_right (by omega)]
        exact add_nonneg (mul_nonneg hM (pow_nonneg ha.le _)) (mul_nonneg hE
          (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg ha.le _) (hd_nonneg k)))
  have hd := criticalReferenceCausalMemory_le_of_recurrence d ha.le hb hab hM hE hsmall hrec
  intro j hj
  refine ⟨?_, ?_⟩
  · rw [← hd_eq _ (hj.trans (Nat.le_succ _))]
    exact hd j
  have hp (k : ℕ) (hk : k ≤ j) :
      l k = criticalExtendComplexPrefix (j := j) (fun i => l i.val) k := by
    simp only [criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  have hβ :
      coefficientRgComplexReferencePrefixBeta D j (fun k => l k.val) =
        coefficientRgPrescribedReferencePrefixBeta D j (fun k => l k, fun k => w k) := by
    rw [coefficientRgComplexReferencePrefixBeta_eq_prescribed]
    congr 1
    exact Prod.ext rfl (funext fun k => (causalScalar_congr_quartic_prefix D j hp
      k.val (Nat.le_of_lt k.isLt)).symm)
  let B := coefficientRgPrescribedReferencePrefixBeta D j (fun k => l k, fun k => z k)
  have hV := (hVariation j hj).2
  change _ ≤ E * ∑ k : Fin (j+1), a^(j-k.val) * ‖z k - w k‖ at hV
  rw [hEq j hj] at hV
  have hsum :
      (∑ k ∈ Finset.range (j+1), a^(j-k) * d k) ≤
        (2 * M) * ((1 - a/b)⁻¹ * b^j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (criticalBeta_memory_sum_le ha.le hb hab j) (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      (mul_le_mul_of_nonneg_left (hd k) (pow_nonneg ha.le _)).trans_eq (by ring)
  rw [hβ]
  calc
    _ ≤ ‖I j - B‖ + ‖B - coefficientRgPrescribedReferencePrefixBeta D j
        (fun k => l k, fun k => w k)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A * a^j + E * ((2*M) * ((1-a/b)⁻¹*b^j)) :=
      add_le_add (hSeed j hj).2 (hV.trans (mul_le_mul_of_nonneg_left hsum hE))
    _ ≤ A * b^j + (2*M) * (b/2) * b^j := by
      rw [show E * ((2*M)*((1-a/b)⁻¹*b^j)) = (2*M)*(E*(1-a/b)⁻¹)*b^j by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab.le _) hA)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity))
          (pow_nonneg hb.le _))
    _ = _ := by dsimp only [M]; ring

end TiltedIsing.Impl.Reference
