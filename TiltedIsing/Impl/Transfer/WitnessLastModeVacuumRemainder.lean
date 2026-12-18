-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Comparing the vacuum factor with its infinite-volume density -/

public section

namespace TiltedIsing.Impl.Transfer

open scoped Topology

/-- The finite sum of actual complex shell increments differs from
the infinite bulk vacuum sum by a uniformly bounded quantity when
the shell and tail rates of the proof of Proposition 5.37 [`prop:last-mode-source-formula`] are available. The
bulk increments are densities and the factor V is the volume.
The estimate keeps the full complex remainder. -/
theorem witnessLastMode_vacuumRemainder_le_of_shellBounds (H A c : ℝ)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ C > 0, ∀ (N V s₀ δ : ℝ), 0 < N → 0 ≤ V → V ≤ H * N^2 → 0 < s₀ → 0 ≤ δ →
      ∀ J : ℕ, N * (s₀ * dyadicScale J) ≤ A →
      ∀ torus bulk : ℕ → ℂ, Summable (fun j => ‖bulk j‖) →
        (∀ j < J, ‖torus j - (V : ℂ) * bulk j‖ ≤ V *
          (δ * (s₀ * dyadicScale j)^2 * Real.exp (-c * Real.sqrt (N * (s₀ * dyadicScale j))))) →
        (∀ j, ‖bulk j‖ ≤ δ * (s₀ * dyadicScale j)^2) →
        ‖(∑ j ∈ Finset.range J, torus j) - (V : ℂ) * (∑' j, bulk j)‖ ≤ C * δ := by
  obtain ⟨C, hC, hnum⟩ := witnessLastMode_vacuumError_sum_le H A c hH hA hc
  refine ⟨C, hC, ?_⟩
  intro N V s₀ δ hN hV hvol hs₀ hδ J hstop torus bulk hb hlocal hbulk
  let scale (j : ℕ) := s₀ * dyadicScale j
  have hd (j : ℕ) : dyadicScale j = (1 / 2 : ℝ)^j := by
    rw [dyadicScale, show (1/2 : ℝ) = Real.exp (- Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div],
      ← Real.exp_nat_mul]
    congr 1
    ring
  have hmajor : Summable (fun l : ℕ => δ * scale (J + l)^2) := by
    have he (l : ℕ) : δ * scale (J + l)^2 = (δ * scale J^2) * (1 / 4 : ℝ)^l := by
      have hadd : scale (J + l) = scale J * dyadicScale l := by
        simp only [scale, hd, pow_add, mul_assoc]
      have hpow : dyadicScale l ^ 2 = (1 / 4 : ℝ)^l := by
        rw [hd, ← pow_mul, mul_comm l 2, pow_mul]
        norm_num
      rw [hadd, mul_pow, hpow, mul_assoc]
    simp_rw [he]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail : Summable (fun l : ℕ => ‖bulk (J+l)‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => hbulk (J+l))
  have hbulkSplit : (∑ j ∈ Finset.range J, bulk j) + (∑' l, bulk (J+l)) = ∑' j, bulk j := by
    simpa only [add_comm J] using hb.of_norm.sum_add_tsum_nat_add J
  have heq : (∑ j ∈ Finset.range J, torus j) - (V : ℂ) * (∑' j, bulk j) =
      (∑ j ∈ Finset.range J, (torus j - (V : ℂ) * bulk j)) -
        (V : ℂ) * (∑' l, bulk (J+l)) := by
    rw [← hbulkSplit, mul_add, Finset.sum_sub_distrib, Finset.mul_sum]
    abel
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  have hprefix : ‖∑ j ∈ Finset.range J, (torus j - (V : ℂ) * bulk j)‖ ≤ V *
      (∑ j ∈ Finset.range J, δ * scale j^2 * Real.exp (-c * Real.sqrt (N * scale j))) := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hlocal j (Finset.mem_range.mp hj))
  have hsuffix : ‖(V : ℂ) * (∑' l, bulk (J+l))‖ ≤ V * (∑' l, δ * scale (J+l)^2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm htail).trans
      (htail.tsum_le_tsum (fun l => hbulk (J+l)) hmajor)) hV
  calc
    _ ≤ _ := add_le_add hprefix hsuffix
    _ = _ := (mul_add ..).symm
    _ ≤ C * δ := hnum N V s₀ δ hN hV hvol hs₀ hδ J hstop

end TiltedIsing.Impl.Transfer
