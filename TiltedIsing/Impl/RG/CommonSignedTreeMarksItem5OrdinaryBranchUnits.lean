-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySlopeSlice
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SinePairingUnits

import Mathlib.Tactic

/-! # Field-unit transport for the actual inherited branching count -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- One incoming normalizer is paid at each child's original degree.
The paired covariance restores one power of the ratio for every
contracted pair. The surviving power is determined by the output degree. -/
theorem item5_ordinaryBranch_normalizer_mul_pairPower {r : ℕ}
    (d : JetKernelOneStepColorDatum r) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ‖ζ‖ ^ d.pairs * (∏ i, ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖) =
      ‖ζ⁻¹ ^ (d.external / 2)‖ := by
  have heven {n : ℕ} (h : Even n) : n / 2 * 2 = n := by
    obtain ⟨k, hk⟩ := h
    omega
  have htotal :
      (∑ i, (d.degree i + 2) / 2) = d.pairs + d.external / 2 := by
    have he := d.total_degree
    have htwo (i : Fin r) := heven (d.even i)
    have hout := heven d.external_even
    have hs : (∑ i : Fin r, (d.degree i + 2) / 2 * 2) = ∑ i, (d.degree i + 2) :=
      Finset.sum_congr rfl (fun i _ => htwo i)
    rw [← hs, ← Finset.sum_mul] at he
    omega
  simp only [norm_pow, norm_inv]
  rw [Finset.prod_pow_eq_pow_sum, htotal, pow_add]
  have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]

/-- The engineering weight at the literal paired covariance and
normalized child coefficients is the canonical old-unit counting
weight. Both the residual pairs and the selected tree lines carry
the same field conversion. -/
theorem item5_ordinaryBranch_paired_engineering {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (hpair : r - 1 ≤ d.pairs)
    (b s c₁ cΓ : ℝ) (ζ : ℂ)
    (hb : 0 < b) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    let N := d.external
    let H := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d.degree i + 2 - d.retained i))
    b ^ N * (s / 2) ^ ((N : ℝ) / 2 - 2) * ‖(r.factorial : ℂ)⁻¹‖ *
      (‖jetKernelOneStepDatumNormalization d.family‖ / (N.factorial : ℝ)) *
      ((‖ζ‖ * cΓ * s) ^ (d.pairs - (r - 1)) * (‖ζ‖ * c₁ / s) ^ (r - 1)) * (H : ℝ) *
      (∏ i, ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖) =
      sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ) *
        ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) := by
  intro N H
  have hp : (‖ζ‖ * cΓ * s) ^ (d.pairs - (r - 1)) * (‖ζ‖ * c₁ / s) ^ (r - 1) =
      ‖ζ‖ ^ d.pairs * ((cΓ * s) ^ (d.pairs - (r - 1)) * (c₁ / s) ^ (r - 1)) := by
    rw [mul_assoc ‖ζ‖ cΓ s, mul_div_assoc,
      mul_pow ‖ζ‖ (cΓ * s), mul_pow ‖ζ‖ (c₁ / s), mul_mul_mul_comm,
      ← pow_add, Nat.sub_add_cancel hpair]
  rw [hp, ← sineBranchWeight_eq_engineering_of_history d hpair b s c₁ cΓ ζ hb hs hcΓ hζ]
  rw [← item5_ordinaryBranch_normalizer_mul_pairPower d hζ]
  ring

end TiltedIsing.Impl.RG.Packet3
