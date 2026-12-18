-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedCount
import TiltedIsing.Impl.RG.JetKernelOneStepEngineering
import Mathlib.Tactic

/-! # Engineering weights for localized one-source contractions -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The dimensionless weights of a one-source contraction, before the input
factorials are canceled. The source supplies the same extra power of shell
area at the input and output. The factor `L ^ (2 * n)` from the low tests stays
in the retained-field cost (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGLocalized_engineering_factor
    (r q k : ℕ) (ρin ρout s cΓ L : ℝ) (ζ : ℂ)
    (hρ : 0 < ρin) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    L ^ (2 * (2 * k)) * ρout ^ (2 * k) * (s / 2) ^ k *
      ‖ζ⁻¹ ^ k‖ * ‖(r.factorial : ℂ)⁻¹‖ * (cΓ * s) ^ q =
      ((L ^ 2 * (ρout / ρin) / Real.sqrt (2 * ‖ζ‖)) ^ (2 * k) / (r.factorial : ℝ) *
        (Real.sqrt cΓ / ρin) ^ (2 * q)) *
        ρin ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k) := by
  have h := jetKernelOneStep_engineering_factor r q k ρin s cΓ ζ hρ hs hcΓ hζ
  have he : (((2 * k : ℕ) : ℝ) / 2 - 2) = (k : ℝ) - 2 := by push_cast; ring
  rw [he, Real.rpow_sub (by positivity : 0 < s / 2), Real.rpow_natCast, Real.rpow_two] at h
  have hs0 : s ≠ 0 := hs.ne'
  have hρ0 : ρin ≠ 0 := hρ.ne'
  have hL := congrArg (fun y : ℝ =>
    (L ^ 2 * (ρout / ρin)) ^ (2 * k) * (s / 2) ^ 2 * y) h
  convert hL using 1 <;>
    simp only [mul_pow, div_pow, one_pow] <;>
    field_simp <;> ring

/-- A fixed retained degree vector assigns one dimensionless factor per
retained field and one per contracted field. This is the factor used by
the counted branching sum. -/
theorem sourceRGLocalized_retained_contracted_powers {r q k : ℕ}
    (d e : Fin (r + 1) → ℕ) (hle : ∀ i, e i ≤ d i + 2)
    (hret : ∑ i, e i = 2 * k)
    (hdegree : ∑ i, (d i + 2) = 2 * q + 2 * k) (a τ : ℝ) :
    (∏ i, a ^ e i * τ ^ (d i + 2 - e i)) = a ^ (2 * k) * τ ^ (2 * q) := by
  have hsub : ∑ i, (d i + 2 - e i) = 2 * q := by
    rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => hle i), hdegree, hret]
    omega
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hret, hsub]

/-- For an even retained sector with enough pairs for its spanning tree,
the selected localized estimate has exactly the branching count and
the degree weights of the children. The factor of shell area in the
marked child cancels the extra shell-area factor in the localized
estimate (eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGLocalized_selection_engineering {r q k : ℕ}
    (d e : Fin (r + 1) → ℕ) (hle : ∀ i, e i ≤ d i + 2)
    (hret : ∑ i, e i = 2 * k)
    (hdegree : ∑ i, (d i + 2) = 2 * q + 2 * k) (hqr : r ≤ q)
    (root : Fin (r + 1)) (M : Fin (r + 1) → ℝ)
    (ρin ρout s L c₁ cΓ C b : ℝ) (ζ : ℂ)
    (hρ : 0 < ρin) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    let a := L ^ 2 * (ρout / ρin) / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt cΓ / ρin
    let lam := max C c₁ / cΓ
    let A i := (if i = root then s ^ 2 else 1) *
      (ρin ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * M i
    (ρout ^ (2 * k) * (s / 2) ^ k * ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖) *
      ((∏ i, ((d i + 2).choose (e i) : ℝ)) *
        sourceRGLocalizedSelectionFactor d e s L c₁ cΓ C b * ∏ i, M i) =
      ((4 * L + 2) * (2 / b ^ 2) / 4) *
        ((4 * lam ^ r / ((r + 1).factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
          (∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ (e i) * τ ^ (d i + 2 - e i)) *
          ∏ i, A i) := by
  intro a τ lam A
  have hq : ((∑ i, (d i + 2)) - ∑ i, e i) / 2 = q := by
    rw [hdegree, hret]
    omega
  have hline : max C c₁ * s = (cΓ * s) * lam := by
    dsimp only [lam]
    field_simp
  have hp : (cΓ * s) ^ (q - r) * (max C c₁ * s) ^ r = (cΓ * s) ^ q * lam ^ r := by
    rw [hline, mul_pow (cΓ * s) lam, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hqr]
  have hroot : (∏ i : Fin (r + 1), if i = root then s ^ 2 else 1) = s ^ 2 := by simp
  have hA : (∏ i, A i) =
      s ^ 2 * (ρin ^ (2 * q + 2 * k) * (Real.sqrt s) ^ (2 * q + 2 * k) /
        ∏ i, ((d i + 2).factorial : ℝ)) * ∏ i, M i := by
    dsimp only [A]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hroot,
      Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hdegree]
  have heng := sourceRGLocalized_engineering_factor (r + 1) q k ρin ρout s cΓ L ζ
    hρ hs hcΓ hζ
  change _ = (a ^ (2 * k) / ((r + 1).factorial : ℝ) * τ ^ (2 * q)) *
    ρin ^ (2 * q + 2 * k) * _ at heng
  rw [hA]
  unfold sourceRGLocalizedSelectionFactor
  dsimp only
  rw [hret]
  have hfields :
      (∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ e i * τ ^ (d i + 2 - e i)) =
        (∏ i, ((d i + 2).choose (e i) : ℝ)) * (a ^ (2 * k) * τ ^ (2 * q)) := by
    simp_rw [mul_assoc]
    rw [Finset.prod_mul_distrib, sourceRGLocalized_retained_contracted_powers d e hle hret hdegree]
  rw [hfields]
  -- Regroup the line and determinant powers, then apply the engineering identity.
  calc
    _ = (L ^ (2 * (2 * k)) * ρout ^ (2 * k) * (s / 2) ^ k *
        ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ * (cΓ * s) ^ q) *
        (((4 * L + 2) * (2 / b ^ 2)) * lam ^ r * s ^ 2 *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
          (∏ i, ((d i + 2).choose (e i) : ℝ)) * (∏ i, M i) /
          ∏ i, ((d i + 2).factorial : ℝ)) := by
      have hq' : ((∑ i, (d i + 2)) - 2 * k) / 2 = q := by simpa only [hret] using hq
      rw [hq']
      linear_combination
        (ρout ^ (2 * k) * (s / 2) ^ k * ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ *
          (∏ i, ((d i + 2).choose (e i) : ℝ)) * L ^ (2 * (2 * k)) * s ^ 2 *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
          ((4 * L + 2) * (2 / b ^ 2)) * (∏ i, M i) /
          ∏ i, ((d i + 2).factorial : ℝ)) * hp
    _ = _ := by rw [heng]; ring

end TiltedIsing.Impl.RG
