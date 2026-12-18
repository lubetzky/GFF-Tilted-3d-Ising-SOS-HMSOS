-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceColorFactor

import Mathlib.Tactic

/-! # Ordinary engineering count for one covariance birth color -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem permAverage_sum_const {I : Type*} [Fintype I] (n : ℕ) (W N P B Q : ℝ) :
    (∑ _ : Equiv.Perm (Fin n), ∑ _ : I, (n.factorial : ℝ)⁻¹ * W * N * P * B * Q) =
      ∑ _ : I, W * N * P * B * Q := by
  let V := W * N * P * B * Q
  have hm : (n.factorial : ℝ)⁻¹ * W * N * P * B * Q = (n.factorial : ℝ)⁻¹ * V := by
    unfold V
    ac_rfl
  simp only [hm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
  have he : (n.factorial : ℝ) * ((Fintype.card I : ℝ) * ((n.factorial : ℝ)⁻¹ * V)) =
      (Fintype.card I : ℝ) * (((n.factorial : ℝ) * (n.factorial : ℝ)⁻¹) * V) := by ac_rfl
  rw [he, mul_inv_cancel₀ (by positivity : (n.factorial : ℝ) ≠ 0), one_mul]

private theorem le_of_permAverage {I : Type*} [Fintype I] (n : ℕ) {W N P B Q C : ℝ}
    (h : (∑ _ : Equiv.Perm (Fin n), ∑ _ : I, (n.factorial : ℝ)⁻¹ * W * N * P * B * Q) ≤ C) :
    (∑ _ : I, W * N * P * B * Q) ≤ C :=
  (permAverage_sum_const (I := I) n W N P B Q).ge.trans h

/-- Specialize the covariance color count to an empty source word.
The ordinary placement has already summed the normalized exterior
permutation average. -/
theorem item5_ordinaryCovariance_colorFactor_le {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (h₀ : ChannelIx d.family)
    {b s c₁ cΓ L U activity : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hL : 0 < L) (hU : 0 ≤ U)
    (hζ : L ≤ ‖ζ‖) (hact : 0 ≤ activity) :
    let n i := (d.family.words i).length
    let g i := b ^ n i / (n i).factorial * s ^ ((n i : ℝ) / 2 - 2)
    let W := b ^ d.external / d.external.factorial * (s / 2) ^ ((d.external : ℝ) / 2 - 2)
    let G := (U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (d.pairs - r)
    let price := activity * ((r : ℝ) + (d.pairs - r : ℕ) ^ 2)
    (∑ _ : ChannelIx d.family,
      W * ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family‖ *
        (price * G) * (∏ i, (g i)⁻¹) * ∏ i, ‖ζ⁻¹ ^ (n i / 2)‖) ≤
      price * sineBranchWeight d (1 / Real.sqrt (2 * L))
        (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ) := by
  intro n g W G price
  have hexp (k : ℕ) : -engineeringDimension k 0 = (k : ℝ) / 2 - 2 := by
    unfold engineeringDimension
    push_cast
    ring
  have hraw := item5_rootedCovariance_colorFactor_le d h₀ [] (fun i => i.elim0)
    ζ hb hs hc₁ hcΓ hL hU hζ hact
  simp only [List.length_nil, item5AllocationSlots, List.finRange_zero, List.filterMap_nil,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Finset.prod_const_one, mul_one, pow_zero,
    hexp] at hraw
  have h := le_of_permAverage (I := ChannelIx d.family) d.external hraw
  with_reducible exact h

end TiltedIsing.Impl.RG.Packet3
