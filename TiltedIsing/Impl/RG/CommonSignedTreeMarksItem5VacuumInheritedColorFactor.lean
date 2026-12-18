-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEngineering
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum

import Mathlib.Tactic

/-! # Field and degree normalization of an inherited vacuum channel -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- The incoming field divisor from all children cancels one factor of
the old-unit incoming ratio for every Wick pair. All original degree
factorials, the source allocation and the outgoing scalar scale are
included in this identity. -/
theorem inheritedVacuum_colorFactor {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (e : SourceWord) (he : e.length = m + 1)
    (owner : Fin (m + 1) → Fin (r + 1))
    {b s c₁ cΓ : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    let q := vacuumPairs d
    let ord i := (item5AllocationSlots owner i).length
    let n i := d.degree i + 2
    let g i := b ^ n i / (n i).factorial * s ^ (-engineeringDimension (n i) (ord i))
    r ≤ q →
    ENNReal.ofReal ((s / 2) ^ (-engineeringDimension 0 (m + 1))) *
        (‖parentNormalizer d owner‖ₑ *
          ENNReal.ofReal ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) *
          ∏ i, (ENNReal.ofReal (g i))⁻¹) *
        (∏ i, ‖ζ⁻¹ ^ (n i / 2)‖ₑ) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) *
        ((m + 1).factorial : ℝ)⁻¹ * (∏ i, ((ord i).factorial : ℝ)) *
        (((r + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ r *
          ∏ i, (Real.sqrt (cΓ / ‖ζ‖) / b) ^ n i)) := by
  intro q ord n g hqr
  let own := owner ∘ Fin.cast he
  have hlen (i : Fin (r + 1)) : (subword e own i).length = ord i := by
    let E : {l : Fin e.length // own l = i} ≃ {l : Fin (m + 1) // owner l = i} :=
      (finCongr he).subtypeEquivOfSubtype (p := fun t => owner t = i)
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (((item5SubwordSlotEquiv e own i).trans E).trans (item5AllocationSlotsEquiv owner i).symm)
  have hn (i : Fin (r + 1)) : Even (n i) := d.even i
  have hhalf : ∑ i, n i / 2 = q := by
    have htotal : ∑ i, n i = q + q := d.sum_degree_eq
    have htwo (i : Fin (r + 1)) : 2 * (n i / 2) = n i := by
      obtain ⟨k, hk⟩ := hn i
      omega
    have hsum : 2 * (∑ i, n i / 2) = q + q := by
      rw [Finset.mul_sum, ← htotal]
      exact Finset.sum_congr rfl fun i _ => htwo i
    omega
  let v := ‖ζ‖
  have hv : 0 < v := norm_pos_iff.mpr hζ
  have hprod : (∏ i, ‖ζ⁻¹ ^ (n i / 2)‖) = v⁻¹ ^ q := by
    simp only [norm_pow, norm_inv, Finset.prod_pow_eq_pow_sum, hhalf, v]
  have hratio : (c₁ / v) / (cΓ / v) = c₁ / cΓ := by
    field_simp [hv.ne', hΓ.ne']
  have hrescale :
      ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) * v⁻¹ ^ q =
        ((cΓ / v * s) ^ (q - r) * ((c₁ / v) / s) ^ r) := by
    have hpow : v⁻¹ ^ q = v⁻¹ ^ (q - r) * v⁻¹ ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hqr]
    rw [hpow]
    rw [show cΓ / v * s = (cΓ * s) * v⁻¹ by ring,
      show (c₁ / v) / s = (c₁ / s) * v⁻¹ by ring]
    simp only [mul_pow]
    ring
  have hpower :
      (s / 2) ^ (-engineeringDimension 0 (m + 1)) =
        (2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * s ^ ((e.length : ℝ) - 2) := by
    have hdim : -engineeringDimension 0 (m + 1) = (e.length : ℝ) - 2 := by
      simp [engineeringDimension, he]
    rw [hdim, Real.div_rpow hs.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, mul_comm,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    rw [he]
    norm_num [Nat.cast_add]
  have hg' (i : Fin (r + 1)) : g i = sineBranchDegreeWeight b s (n i) * s ^ (ord i) := by
    unfold g sineBranchDegreeWeight
    have hdim : -engineeringDimension (n i) (ord i) = (n i : ℝ) / 2 - 2 + ord i := by
      unfold engineeringDimension
      ring
    rw [hdim, Real.rpow_add hs, Real.rpow_natCast]
    ring
  have hg (i : Fin (r + 1)) : 0 < g i := by unfold g; positivity
  have hengineering := item5_vacuumHistory_engineering d e own (c₁ := c₁ / v) hb hs (div_pos hΓ hv) hqr
  change s ^ ((e.length : ℝ) - 2) * ‖jetKernelOneStepDatumNormalization d.family‖ *
      ((cΓ / v * s) ^ (q - r) * ((c₁ / v) / s) ^ r) =
    ((c₁ / v) / (cΓ / v)) ^ r *
      ∏ i, (Real.sqrt (cΓ / v) / b) ^ n i *
        (sineBranchDegreeWeight b s (n i) * s ^ (subword e own i).length) at hengineering
  simp_rw [hlen, ← hg', hratio] at hengineering
  have hcancel : (∏ i, g i) * ∏ i, (g i)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hg i).ne'
  have hN :
      ‖parentNormalizer d owner‖ =
        ((m + 1).factorial : ℝ)⁻¹ * ((r + 1).factorial : ℝ)⁻¹ *
          ‖jetKernelOneStepDatumNormalization d.family‖ *
          ∏ i, ((ord i).factorial : ℝ) := by
    simp only [parentNormalizer, norm_mul, norm_inv, Complex.norm_natCast, norm_prod, ord]
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos (hg _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hg i).le),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hpower, hN, hprod]
  calc
    _ = (2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
        ((r + 1).factorial : ℝ)⁻¹ * (∏ i, ((ord i).factorial : ℝ)) *
        (s ^ ((e.length : ℝ) - 2) * ‖jetKernelOneStepDatumNormalization d.family‖ *
          (((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) * v⁻¹ ^ q)) *
        ∏ i, (g i)⁻¹ := by ac_rfl
    _ = _ := by
      rw [hrescale, hengineering, Finset.prod_mul_distrib]
      calc
        _ = ((∏ i, g i) * ∏ i, (g i)⁻¹) *
            ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
              (∏ i, ((ord i).factorial : ℝ)) * (((r + 1).factorial : ℝ)⁻¹ *
                (c₁ / cΓ) ^ r * ∏ i, (Real.sqrt (cΓ / v) / b) ^ n i)) := by ac_rfl
        _ = _ := by rw [hcancel, one_mul]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
