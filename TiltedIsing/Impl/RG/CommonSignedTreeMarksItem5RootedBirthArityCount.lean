-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedArityCount

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedArityCount
import Mathlib.Tactic

/-! # Paying the incoming-ratio degree allowance in the complete branch count -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem sineBranchWeight_degreeAllowance {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (a θ lam u : ℝ) :
    u ^ (∑ i, (d.degree i + 2)) * sineBranchWeight d a θ lam =
      sineBranchWeight d (u * a) (u * θ) lam := by
  unfold sineBranchWeight
  have hdegree (i : Fin r) : d.retained i + (d.degree i + 2 - d.retained i) = d.degree i + 2 := by
    have h := Finset.card_le_univ (d.selection i).val
    rw [(d.selection i).property, Fintype.card_fin] at h
    change d.retained i ≤ d.degree i + 2 at h
    omega
  have hprod :
      (∏ i, (u * a) ^ d.retained i * (u * θ) ^ (d.degree i + 2 - d.retained i)) =
        (∏ i, u ^ (d.degree i + 2)) *
          ∏ i, a ^ d.retained i * θ ^ (d.degree i + 2 - d.retained i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hp : u ^ (d.degree i + 2) = u ^ d.retained i * u ^ (d.degree i + 2 - d.retained i) :=
      (congrArg (u ^ ·) (hdegree i).symm).trans (pow_add _ _ _)
    rw [mul_pow, mul_pow, hp]
    ac_rfl
  rw [hprod, Finset.prod_pow_eq_pow_sum]
  ac_rfl

/-- Count complete branch labels when each child can use one degree
factor from changing the incoming ratio or choosing an untouched
chronological side. The charged spatial and engineering weights are
those of the original child envelopes. -/
theorem item5_rootedBirth_arity_le_of_labelMass {r : ℕ} (hr : 2 ≤ r + 1)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1))
    {b s c₁ cΓ u : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) (hu : 0 ≤ u)
    (hreserve : u * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b)) ≤ 1)
    (A : (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (hfinite : ∀ i, (∑' n, ∑ l, A i n l) < ⊤) :
    (∑' d : JetKernelOneStepColorDatum (r + 1),
      (∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family,
        ENNReal.ofReal (item5InheritedColorFactor d e owner b s c₁ cΓ ζ)) *
        ∏ i, ENNReal.ofReal (u ^ (d.degree i + 2)) *
          ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A i (d.degree i) l else 0) ≤
      ENNReal.ofReal (item5InheritedAllocationFactor e owner) *
        (ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * r) * (c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, ∑' n, ∑ l, A i n l) := by
  let α := ENNReal.ofReal (item5InheritedAllocationFactor e owner)
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let θ := Real.sqrt cΓ / b
  let lam := c₁ / cΓ
  let W (d : JetKernelOneStepColorDatum (r + 1)) :=
    ENNReal.ofReal (sineBranchWeight d (u * a) (u * θ) lam)
  let L (d : JetKernelOneStepColorDatum (r + 1)) :=
    ∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family,
      ENNReal.ofReal (item5InheritedColorFactor d e owner b s c₁ cΓ ζ)
  let m (d : JetKernelOneStepColorDatum (r + 1)) :=
    ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A i (d.degree i) l else 0
  have hrow (d : JetKernelOneStepColorDatum (r + 1)) :
      L d * (∏ i, ENNReal.ofReal (u ^ (d.degree i + 2)) *
        ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A i (d.degree i) l else 0) ≤
        α * (W d * m d) := by
    have h := item5InheritedColorFactor_enormSum_le d e owner ζ hb hs hc₁ hcΓ hζ
    change L d ≤ α * ENNReal.ofReal (sineBranchWeight d a θ lam) at h
    rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => pow_nonneg hu _),
      Finset.prod_pow_eq_pow_sum]
    refine (mul_le_mul_left h _).trans_eq ?_
    unfold W
    rw [← sineBranchWeight_degreeAllowance, ENNReal.ofReal_mul (pow_nonneg hu _)]
    change (α * ENNReal.ofReal (sineBranchWeight d a θ lam)) *
      (ENNReal.ofReal (u ^ (∑ i, (d.degree i + 2))) * m d) =
      α * ((ENNReal.ofReal (u ^ (∑ i, (d.degree i + 2))) *
        ENNReal.ofReal (sineBranchWeight d a θ lam)) * m d)
    ac_rfl
  have hres : u * a + 4 * (u * θ) ≤ 1 := by
    calc
      _ = u * (a + 4 * θ) := by ring
      _ ≤ _ := hreserve
  have hs' := item5_sineBranch_count_le_of_normalizedLabelMass (r := r + 1) hr
    (show 0 ≤ u * a by unfold a; positivity) (show 0 ≤ u * θ by unfold θ; positivity)
    (div_nonneg hc₁ hcΓ.le) hres A hfinite
  refine (ENNReal.tsum_le_tsum hrow).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (by simpa only [Nat.add_sub_cancel] using hs') α

/-- The primitive smallness and degree thresholds leave room for the
normalizer's degree allowance before any source-order choice. -/
theorem item5_rootedBirth_degree_reserve {ζ : ℂ} {b cΓ : ℝ}
    (hζ : (95 / 96 : ℝ) ≤ ‖ζ‖) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b)) ≤ 1 := by
  have hroot : (4 / 3 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hpos : 0 < Real.sqrt (2 * ‖ζ‖) := (by norm_num : (0 : ℝ) < 4 / 3).trans_le hroot
  have hv : 1 / Real.sqrt (2 * ‖ζ‖) ≤ 3 / 4 :=
    (div_le_iff₀ hpos).mpr (by linarith)
  linarith

end TiltedIsing.Impl.RG.Packet3
