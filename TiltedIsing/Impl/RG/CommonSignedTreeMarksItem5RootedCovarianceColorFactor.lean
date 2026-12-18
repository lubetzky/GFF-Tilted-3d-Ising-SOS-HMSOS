-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedBranchUnits
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocationWord

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchCanonicalMass
import Mathlib.Tactic

/-! # Multiplicity and engineering weights of covariance births -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Sum the exterior permutations and complete channels of a covariance
birth color. The suspended ordinary field ratios and the counted number of
line or residual-entry marks give the factor used by the mixed color sum. -/
theorem item5_rootedCovariance_colorFactor_le {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (h₀ : ChannelIx d.family)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1))
    {b s c₁ cΓ L U activity : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hL : 0 < L) (hU : 0 ≤ U)
    (hζ : L ≤ ‖ζ‖) (hact : 0 ≤ activity) :
    let N := d.external
    let m i := (item5AllocationSlots owner i).length
    let n i := (d.family.words i).length
    let g i := b ^ n i / (n i).factorial * s ^ (-engineeringDimension (n i) (m i))
    let norm : ℂ := (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * ∏ i, ((m i).factorial : ℂ)
    let W := b ^ N / N.factorial * (s / 2) ^ (-engineeringDimension N e.length)
    let price := activity * ((r : ℝ) + (d.pairs - r : ℕ) ^ 2)
    let G := (U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (d.pairs - r)
    (∑ _ : Equiv.Perm (Fin N), ∑ _ : ChannelIx d.family,
      (N.factorial : ℝ)⁻¹ * W * ‖norm‖ * (price * G) * (∏ i, (g i)⁻¹) *
        ∏ i, ‖ζ⁻¹ ^ (n i / 2)‖) ≤
      price * ((((2 : ℝ) ^ e.length)⁻¹ * ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((m i).factorial : ℝ))) *
        sineBranchWeight d (1 / Real.sqrt (2 * L)) (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)) := by
  intro N m n g norm W price G
  let I := ChannelIx d.family
  let T := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d.degree i + 2 - d.retained i))
  let Q := ∏ i, ‖ζ⁻¹ ^ (n i / 2)‖
  let V := W * ‖norm‖ * (price * G) * (∏ i, (g i)⁻¹) * Q
  let A := (e.length.factorial : ℝ)⁻¹ * ∏ i, ((m i).factorial : ℝ)
  have hpair : r ≤ d.pairs := (renormalizedVertexBBF_residual_degree h₀.1.property h₀.2.val).2.1
  have hcards : Nat.card I ≤ T := by
    have heq : (fun v : Fin (r + 1) => Nat.card {z : Fin d.pairs ⊕ Fin d.pairs //
          Sum.elim d.family.blackVertex d.family.whiteVertex z = v}) =
        (fun i => d.degree i + 2 - d.retained i) := funext d.capacity
    unfold I ChannelIx T
    rw [← heq]
    exact jetKernelOneStep_wick_histories_card_le d.family.blackVertex d.family.whiteVertex
  have hg (i : Fin (r + 1)) : 0 < g i := by unfold g; positivity
  have hV : 0 ≤ V := by
    have hn : 0 ≤ ∏ i, (g i)⁻¹ := Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hg i).le
    unfold V W G Q price
    positivity
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum : (∑ _ : Equiv.Perm (Fin N), ∑ _ : I, (N.factorial : ℝ)⁻¹ * V) =
      (Nat.card I : ℝ) * V := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin,
      Nat.card_eq_fintype_card]
    rw [mul_left_comm (N.factorial : ℝ), ← mul_assoc (N.factorial : ℝ) (N.factorial : ℝ)⁻¹,
      mul_inv_cancel₀ hfac, one_mul]
  have hlen (i : Fin (r + 1)) : (subword e owner i).length = m i := by
    rw [item5_subword_eq_allocationSlots, List.length_map]
  have heng (i : Fin (r + 1)) : g i = sineBranchDegreeWeight b s (d.degree i + 2) * s ^ m i := by
    have hex : -engineeringDimension (n i) (m i) = ((n i : ℝ) / 2 - 2) + (m i : ℝ) := by
      unfold engineeringDimension
      ring
    unfold g sineBranchDegreeWeight
    rw [hex, Real.rpow_add hs, Real.rpow_natCast, show n i = d.degree i + 2 from d.length i]
    ring
  have hnorm : ‖norm‖ = ‖((r + 1).factorial : ℂ)⁻¹‖ *
      ‖jetKernelOneStepDatumNormalization d.family‖ * A := by
    simp only [norm, norm_mul, norm_inv, Complex.norm_natCast, norm_prod, A]
    ring
  have hweight := item5_sourceBranch_mixed_paired_engineering_le d
    (show r + 1 - 1 ≤ d.pairs by simpa only [Nat.add_sub_cancel] using hpair)
    e owner b s c₁ cΓ L U (fun _ => ζ) hb hs hc₁ hcΓ hL hU (fun _ => hζ)
  let C := (((2 : ℝ) ^ e.length)⁻¹ * A) *
    sineBranchWeight d (1 / Real.sqrt (2 * L)) (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)
  have hcoef : W * ‖norm‖ * G * (T : ℝ) * Q ≤ C * ∏ i, g i := by
    rw [hnorm]
    simp only [hlen, ← heng, Nat.add_sub_cancel, Nat.cast_prod] at hweight
    unfold W G Q N T
    simp only [n, d.length]
    have hrew : U * (c₁ / s) = U * c₁ / s := (mul_div_assoc ..).symm
    rw [hrew, ← mul_assoc U cΓ s]
    calc
      _ = b ^ d.external * (s / 2) ^ (-engineeringDimension d.external e.length) *
          ‖((r + 1).factorial : ℂ)⁻¹‖ *
          (‖jetKernelOneStepDatumNormalization d.family‖ / (d.external.factorial : ℝ)) *
          ((U * cΓ * s) ^ (d.pairs - r) * (U * c₁ / s) ^ r) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d.degree i + 2 - d.retained i)) : ℕ) : ℝ) *
          (∏ i, ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖) * A := by ring
      _ ≤ _ := hweight
  calc
    _ = ∑ _ : Equiv.Perm (Fin N), ∑ _ : I, (N.factorial : ℝ)⁻¹ * V := by
      apply Finset.sum_congr rfl
      intro _ _
      apply Finset.sum_congr rfl
      intro _ _
      simp only [V, Q, mul_assoc]
    _ = (Nat.card I : ℝ) * V := hsum
    _ ≤ (T : ℝ) * V := mul_le_mul_of_nonneg_right (by exact_mod_cast hcards) hV
    _ = price * ((W * ‖norm‖ * G * (T : ℝ) * Q) * (∏ i, (g i)⁻¹)) := by unfold V; ac_rfl
    _ ≤ price * ((C * ∏ i, g i) * ∏ i, (g i)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef
        (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hg i).le)) (by unfold price; positivity)
    _ = _ := by
      rw [Finset.prod_inv_distrib, mul_assoc C,
        mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => (hg i).ne'), mul_one]

end TiltedIsing.Impl.RG.Packet3
