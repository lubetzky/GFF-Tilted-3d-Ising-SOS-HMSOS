-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingMajorant
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingMajorant
import Mathlib.Tactic

/-! # Numerical unary and branching reserves for the corrected endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The counted half-scale correction bounds both sums numerically
from common input, Gram ratio and series caps. The ordinary and marked
degree profiles can vary with the chart. -/
theorem vacuumCorrection_countedMass_of_commonCaps
    {X q τmax : ℝ} (hX : 0 ≤ X) (hq₀ : 0 ≤ q) (hq : q < 1) (hτmax : 0 ≤ τmax) :
    ∀ (A : ℕ → ℕ → ℝ) (hA : ∀ d m, 0 ≤ A d m)
      (hAs : Summable fun u : ℕ × ℕ => A u.1 u.2),
    (∑' d, ∑' m, A d m) ≤ X →
    ∀ {a τ ratio : ℝ}, 0 ≤ a → 0 ≤ τ → 0 ≤ ratio → τ ≤ τmax →
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 → ratio * X / 2 ≤ q →
    let self (u : ℕ × ℕ) := jetKernelOneStepCountedSelf u.1 a τ * A u.1 u.2
    let branch (u : Σ r : ℕ, (Fin (r+2) → ℕ) × ℕ) :=
      jetKernelOneStepCountedBranching (fun i => u.2.1 i + 2) a τ ratio *
        ∑ c ∈ (Finset.univ : Finset (Fin (u.1+2))).piAntidiag u.2.2,
          ∏ i, A (u.2.1 i) (c i)
    Summable self ∧ (∑' u, self u) ≤ 500*τmax^2*X ∧
      Summable branch ∧ (∑' u, branch u) ≤ 2*X*q/(1-q) := by
  intro A hA hAs hMass a τ ratio ha hτ hRatio hτcap hSelf hBranch hMargin self branch
  let S := ∑' d, ∑' m, A d m
  have hS : 0 ≤ S := tsum_nonneg fun d => tsum_nonneg (hA d)
  have hSratio : ratio * S / 2 ≤ q :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMass hRatio) (by norm_num)).trans hMargin
  have hSelfSumm := sourceRGOutgoing_countedSelf_summable_of_childMajorant A hA hAs ha hτ hSelf
  have hBranchSumm : Summable branch :=
    sourceRGOutgoing_countedBranching_summable_of_childMajorant A hA hAs
      ha hτ hRatio hBranch (hSratio.trans_lt hq)
  refine ⟨hSelfSumm, ?_, hBranchSumm, ?_⟩
  · have hC : jetKernelOneStepSelfConstant ≤ 125 := by
      unfold jetKernelOneStepSelfConstant
      exact ciSup_le jetKernelOneStep_self_sequence_bound
    let C := 500*τmax^2
    have hrow (u : ℕ × ℕ) : self u ≤ C * A u.1 u.2 := by
      apply mul_le_mul_of_nonneg_right _ (hA _ _)
      unfold jetKernelOneStepCountedSelf C
      have h₁ := jetKernelOneStep_self_contraction_constant_bound u.1 a τ ha hτ hSelf
      have h₂ := mul_le_mul hC (pow_le_pow_left₀ hτ hτcap 2) (sq_nonneg τ) (by norm_num : (0:ℝ) ≤ 125)
      linarith
    refine (hSelfSumm.tsum_le_tsum hrow (hAs.mul_left C)).trans ?_
    rw [tsum_mul_left, hAs.tsum_prod]
    exact mul_le_mul_of_nonneg_left hMass (by positivity)
  · have hInput := (summable_prod_of_nonneg (fun u : ℕ × ℕ => hA u.1 u.2)).mp hAs
    let Q (r : ℕ) := 2*X*(q^r*q)
    have hQ : Summable Q := ((summable_geometric_of_lt_one hq₀ hq).mul_right q).mul_left _
    have hRow (r : ℕ) : (∑' u, branch ⟨r,u⟩) ≤ Q r := by
      have hF := branchingOrderRow_fixedArity (s := r+2) (by omega)
        A hA hInput.1 hInput.2 ha hτ hRatio hBranch
      refine hF.2.trans ((branchingOrderRow_geometric_le r hRatio hS).trans ?_)
      dsimp only [Q]
      refine (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      · linarith
      · exact mul_le_mul (pow_le_pow_left₀ (by positivity) hSratio _) hSratio (by positivity) (by positivity)
    have hNonneg (u : Σ r : ℕ, (Fin (r+2) → ℕ) × ℕ) : 0 ≤ branch u :=
      branchingOrderRow_nonneg (s := u.1+2) hA ha hτ hRatio u.2
    have hFibre := ((summable_sigma_of_nonneg hNonneg).mp hBranchSumm).2
    rw [hBranchSumm.tsum_sigma]
    refine (hFibre.tsum_le_tsum hRow hQ).trans_eq ?_
    dsimp only [Q]
    rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hq₀ hq]
    ring

end TiltedIsing.Impl.RG.Packet3

