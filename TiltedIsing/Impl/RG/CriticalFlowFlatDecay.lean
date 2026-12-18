-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceMemory
import Mathlib.Tactic

/-! # Quantitative decay after identification of the reference limit -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Weak51
open scoped Topology

/-- Summing the dyadic shift errors gives the rate once the normalized
flat beta has limit zero. Both bounds concern the same beta sequence
after causal normalization (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem referenceFlat_abs_le_of_limit_and_dyadicShift
    (F : ℕ → ℝ) (hLim : Tendsto F atTop (𝓝 0)) {K t : ℝ} (hK : 0 ≤ K)
    (hShift : ∀ j,
      |F (j+1) - F j| ≤ K * |t|^2 * ((2 : ℝ)^(-(1 / 2 : ℝ)))^j) :
    ∀ j, |F j| ≤
      (K / (1 - (2 : ℝ)^(-(1 / 2 : ℝ)))) * |t|^2 * ((2 : ℝ)^(-(1 / 2 : ℝ)))^j := by
  let a := (2 : ℝ)^(-(1 / 2 : ℝ))
  have ha₀ : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have ha₁ : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hSum := summable_geometric_of_lt_one ha₀ ha₁
  intro j
  let c := K * |t|^2 * a^j
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hK (sq_nonneg _)) (pow_nonneg ha₀ _)
  have hN (n : ℕ) : ‖F (j+n) - F j‖ ≤ c * (1-a)⁻¹ := by
    let g (k : ℕ) := F (j+k)
    calc
      ‖F (j+n) - F j‖ = ‖∑ k ∈ Finset.range n, (g (k+1) - g k)‖ := by
        change ‖g n - g 0‖ = ‖∑ k ∈ Finset.range n, (g (k+1) - g k)‖
        rw [Finset.sum_range_sub g n]
      _ ≤ ∑ k ∈ Finset.range n, ‖g (k+1) - g k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, c*a^k := by
        apply Finset.sum_le_sum
        intro k _
        rw [Real.norm_eq_abs]
        calc
          |g (k+1) - g k| ≤ K*|t|^2*a^(j+k) := by
            simpa only [g,Nat.add_assoc] using hShift (j+k)
          _ = c*a^k := by rw [pow_add]; unfold c; ring
      _ ≤ c * (1-a)⁻¹ := by
        rw [← tsum_geometric_of_lt_one ha₀ ha₁,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hSum.sum_le_tsum _ (fun k _ => pow_nonneg ha₀ k)) hc
  have hLim' : Tendsto (fun n => F (j+n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Nat.add_comm,Function.comp_def] using hLim.comp (tendsto_add_atTop_nat j)
  have h := le_of_tendsto' ((hLim'.sub tendsto_const_nhds).norm) hN
  rw [zero_sub,norm_neg,Real.norm_eq_abs] at h
  exact h.trans_eq (by unfold c; rw [div_eq_mul_inv]; ring)

/-- On the selected reference chart, the comparison along a convergent
trajectory and the flat shift suffice for the quadratic flat bound.
The paired reference estimate supplies the continuity in the entire
prescribed quartic prefix. The comparison and shift remain separate
inputs at every depth (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem physicalReferenceFlat_abs_le_on_member_of_trajectoryComparison_and_dyadicShift
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ : ℝ, 0 < S ∧ 0 < e₀ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ), 0 < e → e ≤ e₀ →
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          let β := coefficientRgComplexReferencePrefixBeta D
          let F (t : ℝ) (j : ℕ) := (β j (fun _ => (t : ℂ))).re
          let a := (2 : ℝ)^(-(1 / 2 : ℝ))
          ∀ (l : ℕ → ℝ) (t : ℝ) {K Cg : ℝ}, 0 ≤ K → |t| ≤ 3*e → (∀ k, |l k| ≤ 3*e) →
            Tendsto l atTop (𝓝 t) →
            (∀ j, |(β j (fun k => (l k.val : ℂ))).re - (l (j+1) - l j)| ≤ Cg*a^j) →
            (∀ j, |F t (j+1) - F t j| ≤ K*|t|^2*a^j) →
            ∀ j, |F t j| ≤ (K/(1-a))*|t|^2*a^j := by
  obtain ⟨S,e₀,_,Cβ,hS,he₀,_,_,h⟩ :=
    physicalItem4_causalReferenceScalarBeta_on_member support hsupport
  refine ⟨S,e₀,hS,he₀,?_⟩
  intro W s b P hs i y e he he' D β F a l t K Cg hK ht hl hLim hCompare hShift
  have hFlat := referenceFlat_tendsto_zero_of_trajectoryComparison D l t he ht hl hLim hCompare
    (fun j => (h W s b P hs i y e he he' j).2.1)
    (fun j p hp k => ((h W s b P hs i y e he he' j).2.2 p hp k).2)
  exact referenceFlat_abs_le_of_limit_and_dyadicShift (F t) hFlat hK hShift

end TiltedIsing.Impl.RG.Packet3
