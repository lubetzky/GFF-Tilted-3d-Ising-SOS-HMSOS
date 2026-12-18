-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPositiveActivity
public import TiltedIsing.Impl.RG.FirstTreesActualActivity
import Mathlib.Tactic

/-! # Support cardinality reserves at an allocated correction vertex -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped BigOperators ENNReal NNReal

/-- Each source occurrence adds at most two physical locations to the
support. Repeated edges contribute their multiplicity to the available
degree reserve. -/
theorem markedSupport_card_le (S : Finset FieldOccurrence) (μ : FirstBulkSourceMultiIndex) :
    (firstBulkSourceMarkedSupport S μ).card ≤ S.card + 2 * firstBulkSourceDegree μ := by
  classical
  have hedge (e) : (firstBulkSourceEdgeOccurrences e).card ≤ 2 := by
    unfold firstBulkSourceEdgeOccurrences
    exact Finset.card_le_two
  have hμ : μ.support.card ≤ firstBulkSourceDegree μ := by
    unfold firstBulkSourceDegree Finsupp.sum
    calc
      _ = ∑ _e ∈ μ.support, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun e he =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp he)
  unfold firstBulkSourceMarkedSupport
  calc
    _ ≤ S.card + (μ.support.biUnion firstBulkSourceEdgeOccurrences).card :=
      Finset.card_union_le _ _
    _ ≤ S.card + ∑ e ∈ μ.support, (firstBulkSourceEdgeOccurrences e).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ S.card + ∑ _e ∈ μ.support, 2 := Nat.add_le_add_left (Finset.sum_le_sum fun e _ => hedge e) _
    _ ≤ _ := by simpa [Nat.mul_comm] using Nat.add_le_add_left (Nat.mul_le_mul_left 2 hμ) S.card

/-- Paying the support weight in the rooted tree series requires one
exponential degree factor per field and two per source occurrence. -/
theorem markedSupport_rootedWeight_le (S : Finset FieldOccurrence) (μ : FirstBulkSourceMultiIndex)
    {u : ℝ} (hu : 0 ≤ u) :
    TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (firstBulkSourceMarkedSupport S μ) ≤
      ENNReal.ofReal (Real.exp u ^ S.card * Real.exp (2 * u) ^ firstBulkSourceDegree μ) := by
  rw [firstTreeExpWeight_ofReal u hu, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (show ((firstBulkSourceMarkedSupport S μ).card : ℝ) ≤
      (S.card : ℝ) + 2 * (firstBulkSourceDegree μ : ℝ) by exact_mod_cast markedSupport_card_le S μ) hu
  linarith

/-- The support-weighted positive input obeys the marked seed bound
at the enlarged weights. The bound holds for a field or source root. -/
theorem rootedPositiveSeedMass_le_of_markedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c cWide : Pos) {u : ℝ} (hu : 0 ≤ u)
    {ρ ρWide R : ℝ≥0} (hR : 0 < R) (hRWide : ρWide ≤ R)
    (hc : c.val * Real.exp u ≤ cWide.val) (hρ : (ρ : ℝ) * Real.exp (2*u) ≤ ρWide)
    (root : FieldOccurrence) :
    (∑' S : Finset FieldOccurrence, ∑' μ : FirstBulkSourceMultiIndex,
      if μ ≠ 0 ∧ root ∈ firstBulkSourceMarkedSupport S μ then
        ENNReal.ofReal (‖w S μ‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree μ *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))) *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
            (firstBulkSourceMarkedSupport S μ) else 0) ≤
      ENNReal.ofReal ((ρWide : ℝ) / R) * firstBulkSourceMarkedNorm w a cWide R := by
  classical
  have hc₀ : 0 ≤ c.val := c.property.le
  have hcWide₀ : 0 ≤ cWide.val := cWide.property.le
  refine le_trans ?_ (positiveSeedMass_le_of_markedNorm w a cWide hR hRWide root)
  apply ENNReal.tsum_le_tsum
  intro S
  apply ENNReal.tsum_le_tsum
  intro μ
  split_ifs with h
  · refine (mul_le_mul_of_nonneg_left (markedSupport_rootedWeight_le S μ hu) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ‖w S μ‖ * (c.val * Real.exp u) ^ S.card *
          ((ρ : ℝ) * Real.exp (2 * u)) ^ firstBulkSourceDegree μ *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ)) := by
        simp only [mul_pow]
        ring
      _ ≤ _ := by gcongr
  · rfl

end TiltedIsing.Impl.RG.P188
