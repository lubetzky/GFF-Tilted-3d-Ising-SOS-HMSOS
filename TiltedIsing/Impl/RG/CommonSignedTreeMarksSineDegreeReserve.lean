-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchUnits

import Mathlib.Tactic

/-! # Degree reserve for the marked canonical weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- Removing the mark-count reserve at the actual number of pairs
inflates the squared Gram constant by (5/4). The common line envelope
then uses (5/2) times the ordinary line constant. The original
field and sibling factorials still give the canonical weight. -/
theorem sineBranch_markedWeight_eq_engineering_of_history {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (hpair : r - 1 ≤ d.pairs)
    (b s c₁ cΓ η : ℝ) (ζ : ℂ)
    (hb : 0 < b) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt ((5 / 4) * cΓ) / b
    let N := d.external
    let H := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d.degree i + 2 - d.retained i))
    b ^ N * (s / 2) ^ ((N : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ (N / 2)‖ * ‖(r.factorial : ℂ)⁻¹‖ *
      (‖jetKernelOneStepDatumNormalization d.family‖ / (N.factorial : ℝ)) *
      (250 * η * ((5 / 4 : ℝ) ^ d.pairs *
        ((cΓ * s) ^ (d.pairs - (r - 1)) * (2 * c₁ / s) ^ (r - 1)))) * (H : ℝ) =
      (250 * η) * (sineBranchWeight d a τ (2 * (c₁ / cΓ)) *
        ∏ i, sineBranchDegreeWeight b s (d.degree i + 2)) := by
  intro a τ N H
  let w := b ^ N * (s / 2) ^ ((N : ℝ) / 2 - 2) *
    ‖ζ⁻¹ ^ (N / 2)‖ * ‖(r.factorial : ℂ)⁻¹‖ *
    (‖jetKernelOneStepDatumNormalization d.family‖ / (N.factorial : ℝ))
  let line := (5 / 2 : ℝ) * c₁
  let gram := (5 / 4 : ℝ) * cΓ
  have hgram : 0 < gram := mul_pos (by norm_num) hcΓ
  have hscale : (gram * s) ^ (d.pairs - (r - 1)) * (line / s) ^ (r - 1) =
      (5 / 4 : ℝ) ^ d.pairs * ((cΓ * s) ^ (d.pairs - (r - 1)) * (2 * c₁ / s) ^ (r - 1)) := by
    have hL : line / s = (5 / 4 : ℝ) * (2 * c₁ / s) := by dsimp only [line]; ring
    have hG : gram * s = (5 / 4 : ℝ) * (cΓ * s) := by dsimp only [gram]; ring
    rw [hG, hL, mul_pow (5 / 4 : ℝ), mul_pow (5 / 4 : ℝ), mul_mul_mul_comm,
      ← pow_add, Nat.sub_add_cancel hpair]
  have hw := sineBranchWeight_eq_engineering_of_history d hpair b s line gram ζ hb hs hgram hζ
  change w * ((gram * s) ^ (d.pairs - (r - 1)) * (line / s) ^ (r - 1)) * (H : ℝ) =
    sineBranchWeight d a τ (line / gram) * ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) at hw
  have hratio : line / gram = 2 * (c₁ / cΓ) := by
    dsimp only [line, gram]
    field_simp [hcΓ.ne'] <;> ring
  rw [hratio] at hw
  change w * (250 * η * _) * (H : ℝ) = _
  rw [← hscale, ← hw]
  ring

end TiltedIsing.Impl.RG.Packet3
