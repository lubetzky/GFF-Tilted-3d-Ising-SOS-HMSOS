-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchUnits
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover

import Mathlib.Tactic

/-! # Source engineering and allocation factors in the actual arity count -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The positive source order changes the ordinary arity weight by the
exact outgoing factor (2^{-|e|}), with a Taylor allocation factor from
the ordered child words. The incoming degree weight at each child uses
that child's own source order. -/
theorem item5_sourceBranch_paired_engineering {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (hpair : r - 1 ≤ d.pairs)
    (e : SourceWord) (owner : Fin e.length → Fin r)
    (b s c₁ cΓ : ℝ) (ζ : ℂ)
    (hb : 0 < b) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    let N := d.external
    let m (i : Fin r) := (subword e owner i).length
    let A := ((e.length.factorial : ℝ)⁻¹ * ∏ i, (m i).factorial)
    let H := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d.degree i + 2 - d.retained i))
    b ^ N * (s / 2) ^ (-engineeringDimension N e.length) * ‖(r.factorial : ℂ)⁻¹‖ *
      (‖jetKernelOneStepDatumNormalization d.family‖ / (N.factorial : ℝ)) *
      ((‖ζ‖ * cΓ * s) ^ (d.pairs - (r - 1)) * (‖ζ‖ * c₁ / s) ^ (r - 1)) * (H : ℝ) *
      (∏ i, ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖) * A =
      (((2 : ℝ) ^ e.length)⁻¹ * A) *
        sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ) *
        ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) * s ^ m i := by
  intro N m A H
  have h₀ := item5_ordinaryBranch_paired_engineering d hpair b s c₁ cΓ ζ hb hs hcΓ hζ
  have hs₂ : 0 < s / 2 := by positivity
  have hE : -engineeringDimension N e.length = (N : ℝ) / 2 - 2 + (e.length : ℝ) := by
    unfold engineeringDimension
    ring
  rw [hE, Real.rpow_add hs₂, Real.rpow_natCast, div_pow, Finset.prod_mul_distrib]
  have hsum : (∑ i, m i) = e.length := item5_sum_subword_length e owner
  rw [Finset.prod_pow_eq_pow_sum, hsum]
  let K :=
    b ^ N * (s / 2) ^ ((N : ℝ) / 2 - 2) * ‖(r.factorial : ℂ)⁻¹‖ *
      (‖jetKernelOneStepDatumNormalization d.family‖ / (N.factorial : ℝ)) *
      ((‖ζ‖ * cΓ * s) ^ (d.pairs - (r - 1)) * (‖ζ‖ * c₁ / s) ^ (r - 1)) * (H : ℝ) *
      (∏ i, ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖)
  have hK : K = sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ) *
      ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) := h₀
  calc
    _ = (((2 : ℝ) ^ e.length)⁻¹ * A) * K * s ^ e.length := by
      unfold K
      ring
    _ = _ := by rw [hK]; ring

end TiltedIsing.Impl.RG.Packet3
