-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingWeightedColors
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedEngineering
import Mathlib.Tactic

/-! # Dimensionless weights for the full retained branching output -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The uncentered color sum has the usual branching engineering factors
with no low-mode test cost. A retained leg costs (a), a contracted leg
costs (\sqrt{c_\Gamma}/\rho), and each tree edge supplies a factor
(c_1/c_\Gamma) (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGBranchingAnchored_selection_engineering
    {r q k : ℕ} (d e : Fin (r + 1) → ℕ)
    (hle : ∀ i, e i ≤ d i + 2) (hret : ∑ i, e i = 2 * k)
    (hdegree : ∑ i, (d i + 2) = 2 * q + 2 * k) (hqr : r ≤ q)
    (M : Fin (r + 1) → ℝ) (a ρ s c₁ cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) :
    let τ := Real.sqrt cΓ / ρ
    let lam := c₁ / cΓ
    let A i := (ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ) * M i
    let capacity := (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d i + 2 - e i)) : ℝ)
    ((a * (ρ * Real.sqrt s)) ^ (2 * k) / ((r + 1).factorial : ℝ)) *
      ((∏ i, ((d i + 2).choose (e i) : ℝ)) *
        ((1 / ∏ i, ((d i + 2).factorial : ℝ)) *
          (capacity * ((cΓ * s) ^ (q - r) * (c₁ * s) ^ r))) * ∏ i, M i) =
      (lam ^ r / ((r + 1).factorial : ℝ)) * capacity *
        (∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ (e i) * τ ^ (d i + 2 - e i)) *
        ∏ i, A i := by
  intro τ lam A capacity
  have hline : c₁ * s = (cΓ * s) * lam := by
    dsimp only [lam]
    field_simp
  have htree : (cΓ * s) ^ (q - r) * (c₁ * s) ^ r = (cΓ * s) ^ q * lam ^ r := by
    rw [hline, mul_pow (cΓ * s) lam, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hqr]
  have hA : (∏ i, A i) = ((ρ * Real.sqrt s) ^ (2 * q + 2 * k) /
      ∏ i, ((d i + 2).factorial : ℝ)) * ∏ i, M i := by
    dsimp only [A]
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hdegree]
  have hfields :
      (∏ i, ((d i + 2).choose (e i) : ℝ) * a ^ e i * τ ^ (d i + 2 - e i)) =
        (∏ i, ((d i + 2).choose (e i) : ℝ)) * (a ^ (2 * k) * τ ^ (2 * q)) := by
    simp_rw [mul_assoc]
    rw [Finset.prod_mul_distrib,
      sourceRGLocalized_retained_contracted_powers d e hle hret hdegree]
  have hcontract : τ ^ (2 * q) * (ρ * Real.sqrt s) ^ (2 * q) = (cΓ * s) ^ q := by
    have he : τ * ρ = Real.sqrt cΓ := by
      dsimp only [τ]
      exact div_mul_cancel₀ _ hρ.ne'
    rw [← mul_pow, ← mul_assoc τ ρ, he, pow_mul, mul_pow _ _ 2,
      Real.sq_sqrt hcΓ.le, Real.sq_sqrt hs.le]
  rw [htree, hA, hfields, pow_add (ρ * Real.sqrt s), mul_pow a]
  linear_combination
    -((lam ^ r / ((r + 1).factorial : ℝ)) * capacity *
      (∏ i, ((d i + 2).choose (e i) : ℝ)) * a ^ (2 * k) *
      (ρ * Real.sqrt s) ^ (2 * k) / (∏ i, ((d i + 2).factorial : ℝ)) *
      ∏ i, M i) * hcontract

end TiltedIsing.Impl.RG
