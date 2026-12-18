-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryExhaustionEnvelope

import Mathlib.Tactic

/-! # Passing the ordinary joined mass to a coefficient limit -/

public section

open Classical Filter Topology
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Once the moving ordinary remainder converges coefficientwise, its
production joined norm is bounded by the same cutoff occurrence cap.
This supplies the ordinary child norm at the next production shell. -/
theorem ordinaryRemainder_joinedNorm_le_of_cutoffMass_and_limits
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (κ b τ : ℝ) (hτ : 0 ≤ τ) {cap : ENNReal}
    (hlim : ∀ n l x, Tendsto (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n l x)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n l x))) :
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    (∀ F : Item5Cutoff, Item5OrdinaryRow.mass
      (fun r => (B.addressRemainder j r.slot).cutoffMass F w) κ b s s ≤ cap) →
    wickJoinedNormAt (B.ordinaryRemainder j) κ b s ≤ cap := by
  intro s w hcap
  obtain ⟨A, hA, hAs⟩ := B.ordinaryRemainder_env_exhaustion_of_cutoffMass j κ b τ hcap
  rw [← Item5OrdinaryRow.mass_read]
  refine (ENNReal.tsum_le_tsum (fun r => ?_)).trans hAs
  by_cases hr : r.1 = 0
  · simp only [hr, ite_true, zero_le]
  · rw [ite_eq_right hr]
    have hw tags lines edges : 1 ≤ w tags lines edges := by
      simp only [w, Item5AddressFamily.allSegmentsWeight, ite_eq_left trivial]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hτ
        (add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
          (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))))
    letI := Item5Cutoff.exhaustion_neBot
    have ht := ((ENNReal.continuous_const_mul (r.weight_lt_top κ b s s).ne).comp
      continuous_enorm).continuousAt.tendsto.comp (hlim (r.1 + 1) r.2.1 r.2.2.val)
    apply le_of_tendsto ht
    apply Eventually.of_forall
    intro F
    let R := B.addressRemainder j r.slot
    have heq : (R.restrict F).value =
        (B.centeredPrefix F.1 j).ordinary.value (r.1 + 1) r.2.1 r.2.2.val := by
      unfold R
      rw [B.restrict_addressRemainder hValid, B.value_expandRemainder F.1 hValid]
      rfl
    have hmass : ‖(R.restrict F).value‖ₑ ≤ R.cutoffMass F w := by
      change ‖∑ i ∈ R.select F, R.coefficient i‖ₑ ≤ _
      refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact le_mul_of_one_le_right' (hw _ _ _)
    have hterm := (le_iSup (fun G : Item5Cutoff =>
      if r.1 = 0 then 0 else r.weight κ b s s *
        (B.addressRemainder j r.slot).cutoffMass G w) F).trans (hA () r)
    rw [ite_eq_right hr] at hterm
    change r.weight κ b s s *
      ‖(B.centeredPrefix F.1 j).ordinary.value (r.1 + 1) r.2.1 r.2.2.val‖ₑ ≤ A r
    rw [← heq]
    exact (mul_le_mul_right hmass _).trans hterm

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
