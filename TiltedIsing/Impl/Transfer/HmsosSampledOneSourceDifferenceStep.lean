-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceWeightedCount
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceEndpoints
import Mathlib.Tactic

/-! # One weighted step of the source value recursion -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary norm and the current centered value envelope
produce the weighted difference mass at the next scale. The auxiliary
source disc shrinks only to preserve the ordinary arity reserve.
The exact zero derivative and the successor envelope then follow
from the same absolute sums (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceWeightedDifferenceMass_of_valueEnvelope
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s ρ c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel p) {x₀ : ℝ} (hx : 0 ≤ x₀) (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x₀)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hsmall : (c₁ / cΓ) * x₀ < 1 / 2)
    (hself : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hbranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (δ : ℂ → SourceRGRawKernel) (hδ₀ : δ 0 = fun _ _ _ => 0)
    {R : ℝ} (hR : 0 < R)
    (hd : ∀ n α x, DifferentiableAt ℂ (fun t => δ t n α x) 0)
    (hE : HmsosSampledSourceValueEnvelope δ R (hmsosSampledSourceDiscWeight κ ρ s 0)) :
    let F (t : ℂ) := sourceRGRawAdd V.value (δ t)
    let U (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) := deriv (fun t => δ t n α x) 0
    ∃ r > 0, r ≤ R ∧ Nonempty (HmsosSampledSourceWeightedDifferenceMass g F U r ζ
      (hmsosSampledSourceDiscWeight κ ρ (s / 2) 0)) := by
  intro F U
  obtain ⟨M, hM, hMs, hδ⟩ := hE
  let A : SourceRGRawKernel := fun n α x => (M ⟨n, α, x⟩ : ℂ)
  have hA (n α x) : ‖A n α x‖ = M ⟨n, α, x⟩ := by
    unfold A
    rw [Complex.norm_real, Real.norm_of_nonneg (hM _)]
  have hAs : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖A i.1 i.2.1 i.2.2‖ :=
    hMs.congr (fun ⟨n, α, x⟩ => by rw [hA])
  let P := ∑' i : HmsosSampledSourceCoefficient,
    hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖A i.1 i.2.1 i.2.2‖
  have hP : 0 ≤ P := tsum_nonneg fun i => by
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity [G.scale_pos]
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg G.line_pos.le G.gram_pos.le
  obtain ⟨r, hr, hrR, hArity⟩ := hmsosSampledSource_shrinkDisc_of_ordinaryDegreeBudget
    hR hP hlam hsmall
  let B := sourceRGRawOrdinaryValueEnvelope V.value A r
  have hδ' n α x t (ht : t ∈ Metric.ball (0 : ℂ) R) : ‖δ t n α x‖ ≤ ‖A n α x‖ * ‖t‖ := by
    rw [hA]
    exact hδ ⟨n, α, x⟩ t ht
  obtain ⟨hB, hF⟩ := sourceRGRawOrdinaryValueEnvelope_bounds V A δ hr.le hrR G.kappa_nonneg
    hρ G.scale_pos hAs hδ'
  have hVfin : V.FiniteAt κ ρ s := hV.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hMass, hMark, hOrd, hOrdBound⟩ :=
    sourceRGRawOrdinaryValueEnvelope_degreeBudgets G.kappa_nonneg hρ G.scale_pos V hVfin A hAs hr.le
  let m (marked : Prop) (n : ℕ) (K : SourceRGRawKernel) :=
    sourceRGChildMassTerm marked (0 : Fin (n + 2)) κ s 0 K
  let P' (f : ℕ) := if 2 ≤ f then
    ((ρ * Real.sqrt s) ^ (f - 2 + 2) / ((f - 2 + 2).factorial : ℝ)) * ∑' y, m True (f - 2) A y
    else 0
  let N' (f : ℕ) := if 2 ≤ f then
    ((ρ * Real.sqrt s) ^ (f - 2 + 2) / ((f - 2 + 2).factorial : ℝ)) * ∑' y, m False (f - 2) B y
    else 0
  have hP' : Summable P' := (summable_nat_add_iff 2).mp (by
    simp only [P', Nat.le_add_left, ite_true, Nat.add_sub_cancel, m]
    exact hMark)
  have hN' : Summable N' := (summable_nat_add_iff 2).mp (by
    simp only [N', Nat.le_add_left, ite_true, Nat.add_sub_cancel, m]
    exact hOrd)
  have hz : (∑ f ∈ Finset.range 2, N' f) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    simp only [N', ite_eq_right (not_le.mpr (Finset.mem_range.mp hf))]
  have hNsum := hN'.sum_add_tsum_nat_add 2
  rw [hz, zero_add] at hNsum
  have hn : (c₁ / cΓ) * (∑' f, N' f) ≤ 1 / 2 := by
    have hVN := ENNReal.toReal_le_of_le_ofReal hx hV
    refine le_trans ?_ hArity
    apply mul_le_mul_of_nonneg_left _ hlam
    rw [← hNsum]
    simp only [N', Nat.le_add_left, ite_true, Nat.add_sub_cancel, m]
    exact hOrdBound.trans (add_le_add_left hVN _)
  have hsRows := sourceRGRawColorDifferenceRowMass_self_summable_of_degreeMass
    G hρ ζ A B hself (fun n => (hMass n).1) hMark
  have hCount := sourceRGRescaledBranchDifferenceWeight_summable_of_degreeMass
    G hρ ζ A B hB hMass hP' hN' hbranch hn
  have hActive := sourceRGRescaledActiveBranchIndex_summable_of_countedMass g κ ρ s cΓ ζ A B hCount.1
  have hbRows := sourceRGRawColorDifferenceRowMass_branch_summable_of_activeMass g κ ρ s cΓ
    G.kappa_nonneg hρ.le G.scale_pos ζ A B hActive
  have hw (i : HmsosSampledSourceCoefficient) :
      0 < hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 i := by
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity [G.scale_pos]
  have h₀ : F 0 = V.value := by
    funext n α x
    simp [F, hδ₀, sourceRGRawAdd]
  have hU n α x : ‖U n α x‖ ≤ ‖A n α x‖ := by
    apply norm_deriv_le_of_lip' (norm_nonneg _)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with t ht
    simpa only [hδ₀, sub_zero] using hδ' n α x t ht
  refine ⟨r, hr, hrR, ?_⟩
  exact hmsosSampledSourceWeightedDifferenceMass_of_canonicalRows G hρ ζ
    (hmsosSampledSourceDiscWeight κ ρ (s / 2) 0) hw hζ V hx hV hreserve
    (hsmall.le.trans (by norm_num)) F U A B hr h₀
    (fun n hn => hF n (by omega))
    (fun n α x t ht => by
      rw [h₀]
      simpa only [F, sourceRGRawAdd, add_sub_cancel_left] using hδ' n α x t (Metric.ball_subset_ball hrR ht))
    hU (fun n α x => (hd n α x).hasDerivAt.const_add _) hB hMass hsRows hbRows

end TiltedIsing.Impl.RG
