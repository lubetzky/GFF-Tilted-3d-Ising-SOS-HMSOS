-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceRelativeEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceColorFactor

import Mathlib.Tactic

/-! # The counted coefficient of the complete covariance column -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The coefficient remaining after the child label sums is exactly
in the units of the mixed-color covariance count. The common incoming
ratio comes from the new chronological prefix. -/
theorem covarianceColumnCoefficient_sum_le {r m : ℕ}
    (d : JetKernelOneStepColorDatum (r + 2)) (h₀ : ChannelIx d.family)
    (e : SourceWord) (he : e.length = m + 1) (owner : Fin (m + 1) → Fin (r + 2))
    {b s c₁ cΓ L U activity : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hL : 0 < L) (hU : 0 ≤ U)
    (hζ : L ≤ ‖ζ‖) (hact : 0 ≤ activity) :
    let p := owner ∘ Fin.cast he
    let normalizer := ∏ i, ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖ₑ
    let weight := sineBranchWeight d (1 / Real.sqrt (2 * L))
      (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)
    let alloc := ((2 : ℝ) ^ e.length)⁻¹ *
      ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e p i).length.factorial : ℝ))
    (∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family,
      covarianceColumnCoefficient d owner b s (s / 2) c₁ cΓ U activity * normalizer) ≤
      ENNReal.ofReal activity * (ENNReal.ofReal alloc *
        ENNReal.ofReal (((r + 1 + (d.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * weight)) := by
  intro p normalizer weight alloc
  let n (i : Fin (r + 2)) := (d.family.words i).length
  let l i := (item5AllocationSlots owner i).length
  have hlen (i : Fin (r + 2)) : (item5AllocationSlots p i).length = l i := by
    let E : {t : Fin e.length // p t = i} ≃ {t : Fin (m + 1) // owner t = i} :=
      (finCongr he).subtypeEquivOfSubtype (p := fun t => owner t = i)
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (((item5AllocationSlotsEquiv p i).trans E).trans (item5AllocationSlotsEquiv owner i).symm)
  have hsub (i : Fin (r + 2)) : (subword e p i).length = l i := by
    rw [item5_subword_eq_allocationSlots, List.length_map, hlen]
  let g i := b ^ n i / (n i).factorial * s ^ (-engineeringDimension (n i) (l i))
  let A : ℂ := (e.length.factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization d.family * ∏ i, (((l i).factorial : ℂ))
  let W := b ^ d.external / d.external.factorial * (s / 2) ^ (-engineeringDimension d.external e.length)
  let price := activity * ((r + 1 : ℝ) + (d.pairs - (r + 1) : ℕ) ^ 2)
  let G := (U * (c₁ / s)) ^ (r + 1) * (U * (cΓ * s)) ^ (d.pairs - (r + 1))
  let R := (d.external.factorial : ℝ)⁻¹ * W * ‖A‖ * (price * G) * (∏ i, (g i)⁻¹) *
    ∏ i, ‖ζ⁻¹ ^ (n i / 2)‖
  have hg i : 0 < g i := by unfold g; positivity
  have hfac : 0 < (d.external.factorial : ℝ) := by positivity
  have hR : 0 ≤ R := by
    have hprod : 0 ≤ ∏ i, (g i)⁻¹ := Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hg i).le
    unfold R W price G
    positivity
  have heq : covarianceColumnCoefficient d owner b s (s / 2) c₁ cΓ U activity * normalizer =
      ENNReal.ofReal R := by
    unfold covarianceColumnCoefficient R normalizer
    dsimp only
    change (d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal _ * ‖_‖ₑ *
      ENNReal.ofReal _ * (∏ i, (ENNReal.ofReal (g i))⁻¹) * _ = _
    simp only [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos (hg _)]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hg i).le),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg (ζ⁻¹ ^ (n i / 2)))]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    simp only [A, W, price, G, he, n, l, Nat.cast_add, Nat.cast_one]
  have h := item5_rootedCovariance_colorFactor_le (r := r + 1) d h₀ e p ζ
    hb hs hc₁ hcΓ hL hU hζ hact
  have h' : (∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family, R) ≤
      price * (alloc * weight) := by
    dsimp only at h
    simp only [hlen, Nat.cast_add, Nat.cast_one] at h
    have ha : alloc = ((2 : ℝ) ^ e.length)⁻¹ *
        ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((l i).factorial : ℝ)) := by
      unfold alloc
      simp only [hsub]
    rw [ha]
    exact h
  simp only [heq]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hR)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hR)]
  refine (ENNReal.ofReal_le_ofReal h').trans_eq ?_
  have hweight : 0 ≤ weight := by unfold weight sineBranchWeight; positivity
  have halloc : 0 ≤ alloc := by unfold alloc; positivity
  have hprice : price = activity * ((r + 1 + (d.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) := by
    simp only [price, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  let K : ℝ := ((r + 1 + (d.pairs - (r + 1)) ^ 2 : ℕ) : ℝ)
  rw [hprice, show (activity * K) * (alloc * weight) = activity * (alloc * (K * weight)) by ring]
  rw [ENNReal.ofReal_mul hact, ENNReal.ofReal_mul halloc]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
