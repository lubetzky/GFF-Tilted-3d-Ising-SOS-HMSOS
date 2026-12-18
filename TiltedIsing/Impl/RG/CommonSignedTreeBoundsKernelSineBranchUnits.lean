-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchCount
public import TiltedIsing.Impl.RG.JetKernelOneStepPhysicalComparison

import Mathlib.Tactic

/-! # Factorials and scale powers of the canonical sine branching sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The contracted capacities count each black and each white occurrence. -/
theorem sineBranch_capacity_sum {r : ℕ} (d : JetKernelOneStepColorDatum r) :
    (∑ i, (d.degree i + 2 - d.retained i)) = d.pairs + d.pairs := by
  have hc := Fintype.card_congr
    (Equiv.sigmaFiberEquiv (Sum.elim d.family.blackVertex d.family.whiteVertex))
  simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin] at hc
  calc
    _ = ∑ i, Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
        Sum.elim d.family.blackVertex d.family.whiteVertex j = i} :=
      Finset.sum_congr rfl (fun i _ => (d.capacity i).symm)
    _ = _ := by simpa only [← Nat.card_eq_fintype_card, JetKernelOneStepColorDatum.pairs] using hc

/-- Convert a summed complete label slice to its dimensionless activity
at the incoming scale, with one input factorial. -/
@[expose] noncomputable def sineBranchDegreeWeight (b s : ℝ) (f : ℕ) : ℝ :=
  b ^ f * s ^ ((f : ℝ) / 2 - 2) / (f.factorial : ℝ)

/-- The outgoing engineering scale and the genuine field and sibling
factorials factor into the branching weight and the incoming
dimensionless child weights. The inequality is used only when there
exists a compatible history, which implies the displayed pair bound. -/
theorem sineBranchWeight_eq_engineering_of_history {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (hpair : r - 1 ≤ d.pairs)
    (b s c₁ cΓ : ℝ) (ζ : ℂ)
    (hb : 0 < b) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt cΓ / b
    let N := d.external
    let H := Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d.degree i + 2 - d.retained i))
    b ^ N * (s / 2) ^ ((N : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ (N / 2)‖ * ‖(r.factorial : ℂ)⁻¹‖ *
      (‖jetKernelOneStepDatumNormalization d.family‖ / (N.factorial : ℝ)) *
      ((cΓ * s) ^ (d.pairs - (r - 1)) * (c₁ / s) ^ (r - 1)) * (H : ℝ) =
      sineBranchWeight d a τ (c₁ / cΓ) * ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) := by
  intro a τ N H
  have hfactor :
      (cΓ * s) ^ (d.pairs - (r - 1)) * (c₁ / s) ^ (r - 1) =
        (cΓ * s) ^ d.pairs * ((s ^ 2)⁻¹) ^ (r - 1) * (c₁ / cΓ) ^ (r - 1) := by
    have he : d.pairs - (r - 1) + (r - 1) = d.pairs := Nat.sub_add_cancel hpair
    calc
      _ = (cΓ * s) ^ (d.pairs - (r - 1)) * (cΓ * s * ((s ^ 2)⁻¹ * (c₁ / cΓ))) ^ (r - 1) := by
        congr 2
        field_simp
      _ = _ := by
        rw [mul_pow (cΓ * s), ← mul_assoc, ← pow_add, he, mul_pow ((s ^ 2)⁻¹)]
        ring
  have hfac : ‖jetKernelOneStepDatumNormalization d.family‖ / (N.factorial : ℝ) =
      (∏ i, ((d.degree i + 2).factorial : ℝ))⁻¹ := by
    change ‖jetKernelOneStepDatumNormalization d.family‖ / (d.external.factorial : ℝ) = _
    simpa only [mul_one, norm_one, d.length, one_div, JetKernelOneStepColorDatum.external] using
      jetKernelOneStep_datum_normalization_norm d.family 1
  have he : b ^ N * (s / 2) ^ ((N : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ (N / 2)‖ * ‖(r.factorial : ℂ)⁻¹‖ * (cΓ * s) ^ d.pairs =
      (4 / (r.factorial : ℝ) * a ^ N * τ ^ (d.pairs + d.pairs)) *
        ((s ^ 2)⁻¹ * b ^ (d.pairs + d.pairs + N) * (Real.sqrt s) ^ (d.pairs + d.pairs + N)) := by
    obtain ⟨k, hk⟩ := d.external_even
    have hk' : N = 2 * k := by dsimp only [N]; omega
    rw [hk', Nat.mul_div_cancel_left k (by decide)]
    simpa only [a, τ, mul_assoc, show d.pairs + d.pairs = 2 * d.pairs by omega] using
      (jetKernelOneStep_engineering_factor r d.pairs k b s cΓ ζ hb hs hcΓ hζ)
  have hf (i : Fin r) :
      sineBranchDegreeWeight b s (d.degree i + 2) =
        ((s ^ 2)⁻¹ * (b ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2))) *
          (((d.degree i + 2).factorial : ℝ))⁻¹ := by
    unfold sineBranchDegreeWeight
    have h := jetKernelOneStep_input_engineering _ (d.even i) b s hb hs
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    rw [← h, div_eq_mul_inv]
  have hdegree :
      (∏ i, sineBranchDegreeWeight b s (d.degree i + 2)) =
        (((s ^ 2)⁻¹) ^ r * b ^ (d.pairs + d.pairs + N) *
          (Real.sqrt s) ^ (d.pairs + d.pairs + N)) *
          (∏ i, ((d.degree i + 2).factorial : ℝ))⁻¹ := by
    simp_rw [hf]
    rw [Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      d.total_degree]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc, N]
  have hpow : ((s ^ 2)⁻¹) ^ r = (s ^ 2)⁻¹ * ((s ^ 2)⁻¹) ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel d.arity_pos]
  rw [hfactor, hfac, hdegree]
  simp only [sineBranchWeight, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← d.external_eq, sineBranch_capacity_sum]
  calc
    _ = (b ^ N * (s / 2) ^ ((N : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ (N / 2)‖ * ‖(r.factorial : ℂ)⁻¹‖ * (cΓ * s) ^ d.pairs) *
      ((∏ i, ((d.degree i + 2).factorial : ℝ))⁻¹ *
        ((s ^ 2)⁻¹) ^ (r - 1) * (c₁ / cΓ) ^ (r - 1) * (H : ℝ)) := by ring
    _ = _ := by rw [he, hpow]; ring

end TiltedIsing.Impl.RG.Packet3
