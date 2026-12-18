-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalOrderedInitial
public import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTaylor
import Mathlib.Tactic

/-! # The multiplicity factor on the original ordered source slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal Topology

private theorem vacuumPlanar_ultravioletReadout_sub
    (w v : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) {R : ℝ} (hR : 0 < R)
    (hw : Summable fun m : FirstBulkSourceMultiIndex =>
      if m = 0 ∨ ¬ m.support ⊆ F then 0 else ‖w ∅ m‖ * R ^ m.toMultiset.toList.length)
    (hv : Summable fun m : FirstBulkSourceMultiIndex =>
      if m = 0 ∨ ¬ m.support ⊆ F then 0 else ‖v ∅ m‖ * R ^ m.toMultiset.toList.length)
    {n : ℕ} (e : Fin n → F) :
    coefficientRgSourceTaylorReadout
        (coefficientRgFirstStepUltravioletSource (fun S m => w S m - v S m) F) e =
      coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource w F) e -
      coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource v F) e := by
  obtain ⟨P,hP⟩ := coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
    w F hR hw
  obtain ⟨Q,hQ⟩ := coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
    v F hR hv
  have he : coefficientRgFirstStepUltravioletSource (fun S m => w S m - v S m) F =ᶠ[𝓝 0]
      coefficientRgFirstStepUltravioletSource w F - coefficientRgFirstStepUltravioletSource v F := by
    have hb : Metric.eball (0 : CoefficientRgFiniteSource F) (ENNReal.ofReal R) ∈ 𝓝 0 :=
      Metric.eball_mem_nhds _ (ENNReal.ofReal_pos.mpr hR)
    filter_upwards [hb] with A hA
    have hAw : ∀ i : F, ‖A i‖ ≤ R := by
      intro i
      have hn : ‖A‖ < R := by
        have hh : edist A 0 < ENNReal.ofReal R := hA
        rwa [edist_eq_enorm_sub, sub_zero, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] at hh
      exact (norm_le_pi_norm A i).trans hn.le
    have hsum (k : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (hk :
        Summable fun m : FirstBulkSourceMultiIndex =>
          if m = 0 ∨ ¬ m.support ⊆ F then 0 else ‖k ∅ m‖ * R ^ m.toMultiset.toList.length) :
        Summable fun m : FirstBulkSourceMultiIndex =>
          if m = 0 then 0 else k ∅ m * coefficientRgFirstStepSourceMonomial A m := by
      apply Summable.of_norm
      apply hk.of_nonneg_of_le (fun _ => norm_nonneg _)
      intro m
      by_cases hm : m = 0
      · simp [hm]
      by_cases hF : m.support ⊆ F
      · simp only [hm, hF, not_true_eq_false, or_self, ite_false, norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hlen : m.toMultiset.toList.length = ∑ z ∈ m.support, m z := by
          rw [Multiset.length_toList, Finsupp.card_toMultiset]
          rfl
        unfold coefficientRgFirstStepSourceMonomial
        rw [norm_prod, hlen, ← Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro z hz
        rw [dite_eq_left (hF hz), norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hAw ⟨z,hF hz⟩) _
      · have hzero : coefficientRgFirstStepSourceMonomial A m = 0 := by
          obtain ⟨z,hz,hzF⟩ := Finset.not_subset.mp hF
          unfold coefficientRgFirstStepSourceMonomial
          exact Finset.prod_eq_zero hz (by simp [hzF, Finsupp.mem_support_iff.mp hz])
        simp [hm, hF, hzero]
    change coefficientRgFirstStepUltravioletSource (fun S m => w S m - v S m) F A =
      coefficientRgFirstStepUltravioletSource w F A - coefficientRgFirstStepUltravioletSource v F A
    unfold coefficientRgFirstStepUltravioletSource coefficientRgFirstStepSourcePart
    rw [← (hsum w hw).tsum_sub (hsum v hv)]
    apply tsum_congr
    intro m
    split_ifs <;> simp [sub_mul]
  unfold coefficientRgSourceTaylorReadout
  rw [(he.iteratedFDeriv ℂ n).eq_of_nhds,
    iteratedFDeriv_sub_apply hP.analyticAt.contDiffAt hQ.analyticAt.contDiffAt,
    sub_apply, mul_sub]

/-- The ordered readout of the unit coefficient at the multi-index of
the given source tuple. Its value includes the Taylor factorial even
when several of the labelled slots refer to the same source edge. -/
@[expose] noncomputable def vacuumPlanarTaylorMultiplicity
    {F : Finset CoefficientRgEdge} {n : ℕ} (e : Fin n → F) : ℂ :=
  let m := coefficientRgSourceTupleMultiIndex e
  coefficientRgSourceTaylorReadout
    (coefficientRgFirstStepUltravioletSource (fun _ k => if k = m then 1 else 0) F) e

/-- The exact ordered readout is a fixed scalar times the single
coefficient indexed by the edge multiplicities. -/
theorem vacuumPlanar_ultravioletReadout_eq_multiplicity
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) {R : ℝ} (hR : 0 < R)
    (hw : Summable fun m : FirstBulkSourceMultiIndex =>
      if m = 0 ∨ ¬ m.support ⊆ F then 0 else ‖w ∅ m‖ * R ^ m.toMultiset.toList.length)
    {n : ℕ} (e : Fin n → F) :
    coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource w F) e =
      w ∅ (coefficientRgSourceTupleMultiIndex e) * vacuumPlanarTaylorMultiplicity e := by
  classical
  let m := coefficientRgSourceTupleMultiIndex e
  let unit : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ :=
    fun _ k => if k = m then 1 else 0
  let v : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ :=
    fun S k => w ∅ m * unit S k
  have hfinite (a : ℂ) : Summable fun k : FirstBulkSourceMultiIndex =>
      if k = 0 ∨ ¬ k.support ⊆ F then 0 else ‖a * unit ∅ k‖ * R ^ k.toMultiset.toList.length := by
    apply summable_of_ne_finset_zero (s := {m})
    intro k hk
    have hn : k ≠ m := by simpa only [Finset.mem_singleton] using hk
    simp [unit, hn]
  have hv := hfinite (w ∅ m)
  have hv₀ : Summable fun k : FirstBulkSourceMultiIndex =>
      if k = 0 ∨ ¬ k.support ⊆ F then 0 else ‖unit ∅ k‖ * R ^ k.toMultiset.toList.length := by
    simpa only [one_mul] using hfinite 1
  have hsub : Summable fun k : FirstBulkSourceMultiIndex =>
      if k = 0 ∨ ¬ k.support ⊆ F then 0 else ‖w ∅ k - v ∅ k‖ * R ^ k.toMultiset.toList.length := by
    apply (hw.add hv).of_nonneg_of_le (fun k => by split <;> positivity)
    intro k
    by_cases h : k = 0 ∨ ¬ k.support ⊆ F
    · simp [h]
    · simp only [ite_eq_right h, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
  have hbound := norm_coefficientRgUltravioletTaylorReadout_le_of_weightedCoefficients
    (fun S k => w S k - v S k) F hR hsub e
  rw [vacuumPlanar_ultravioletReadout_sub w v F hR hw hv] at hbound
  have hz : ‖w ∅ m - v ∅ m‖ = 0 := by simp [v, unit]
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp (hbound.trans_eq hz))
  obtain ⟨P,hP⟩ := coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
    unit F hR hv₀
  have he : coefficientRgFirstStepUltravioletSource v F =
      fun A => w ∅ m • coefficientRgFirstStepUltravioletSource unit F A := by
    funext A
    change _ = w ∅ m * coefficientRgFirstStepUltravioletSource unit F A
    unfold coefficientRgFirstStepUltravioletSource coefficientRgFirstStepSourcePart
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    split_ifs <;> simp [v, mul_assoc]
  rw [heq, he]
  unfold vacuumPlanarTaylorMultiplicity coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_const_smul_apply' hP.analyticAt.contDiffAt]
  rw [smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

end TiltedIsing.Impl.RG.Packet3

