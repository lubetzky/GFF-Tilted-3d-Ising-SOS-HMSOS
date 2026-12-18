-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # Positive-order infrared spatial estimates

These estimates concern the actual mixed derivatives of the continuous
interpolation, with Euclidean spatial norm, as in Lemma 5.18 [`lem:infrared-covariance`].
-/

public section
open MeasureTheory
open scoped ContDiff FourierTransform
namespace TiltedIsing.Impl.RG

/-- Nonlinear covariance estimates for any fixed coordinate multi-index. -/
theorem shellCovarianceInterpolation_uniform_bound_multiPartial
    (D : InfraredShellData) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor x,
      ‖shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b) x‖ ≤
        C * infraredScale D j ^ (1 + (a + b)) *
          Real.exp (-c * Real.sqrt (infraredScale D j * momentumNorm x)) := by
  obtain ⟨A, B, hA, hB, hj⟩ := rescaledShellMultiplier_uniform_coordinate_jets D
  let f : (ℕ × Fin 2) → ℝ × ℝ → ℂ := fun i => rescaledShellMultiplier D i.1 i.2
  have hf (i : ℕ × Fin 2) : ContDiff ℝ ∞ (f i) := by
    have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => infraredScale D i.1 • q) :=
      contDiff_id.const_smul _
    exact (((shellMultiplier_contDiff D i.1 i.2).comp hmap).const_smul
      (infraredScale D i.1 : ℂ))
  have hs (i : ℕ × Fin 2) : Function.support (f i) ⊆ Metric.closedBall (0 : ℝ × ℝ) 2 := by
    intro q hq
    have h := rescaledShellMultiplier_ne_zero_implies_common_annulus D i.1 i.2 q hq
    simpa only [Metric.mem_closedBall, dist_zero_right] using (momentumProductNorm_le q).trans h.2
  obtain ⟨C, c, hC, hc, hb⟩ := infrared_momentumPower_uniform_fourier_decay f hf hs
    hA hB (fun i => hj i.1 i.2) a b
  refine ⟨((2 * Real.pi) ^ 2)⁻¹ * C, c / Real.sqrt (2 * Real.pi * Real.sqrt 2),
    by positivity, by positivity, ?_⟩
  intro j flavor x
  rw [shellCovarianceInterpolation_multiPartial_rescale]
  exact infrared_scaledInverse_bound hC hc (hb (j, flavor)) _
    (by simp [infraredScale, D.dStar.property]) _ x

/-- Comparison covariance estimates for any fixed coordinate multi-index. -/
theorem shellCovarianceRemainderInterpolation_uniform_bound_multiPartial
    (D : InfraredShellData) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor x,
      ‖shellMultiPartial (shellCovarianceRemainderInterpolation D j flavor) (a, b) x‖ ≤
        C * infraredScale D j ^ (2 + (a + b)) *
          Real.exp (-c * Real.sqrt (infraredScale D j * momentumNorm x)) := by
  obtain ⟨A, B, hA, hB, hj⟩ := rescaledShellMultiplierRemainder_uniform_coordinate_jets D
  let f : (ℕ × Fin 2) → ℝ × ℝ → ℂ := fun i => rescaledShellMultiplierRemainder D i.1 i.2
  have hf (i : ℕ × Fin 2) : ContDiff ℝ ∞ (f i) :=
    rescaledShellMultiplierRemainder_contDiff D i.1 i.2
  have hs (i : ℕ × Fin 2) : Function.support (f i) ⊆ Metric.closedBall (0 : ℝ × ℝ) 2 := by
    intro q hq
    have hmem : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2 := by
      by_contra hn
      exact hq (rescaledShellMultiplierRemainder_eq_zero_of_not_mem_common_annulus D i.1 i.2 q hn)
    simpa only [Metric.mem_closedBall, dist_zero_right] using (momentumProductNorm_le q).trans hmem.2
  obtain ⟨C, c, hC, hc, hb⟩ := infrared_momentumPower_uniform_fourier_decay f hf hs
    hA hB (fun i => hj i.1 i.2) a b
  refine ⟨((2 * Real.pi) ^ 2)⁻¹ * C, c / Real.sqrt (2 * Real.pi * Real.sqrt 2),
    by positivity, by positivity, ?_⟩
  intro j flavor x
  rw [shellCovarianceRemainderInterpolation_multiPartial_rescale]
  exact infrared_scaledInverse_bound hC hc (hb (j, flavor)) _
    (by simp [infraredScale, D.dStar.property]) _ x

/-- Both weighted lattice estimates at every fixed multi-index, together
with absolute summability. The nonlinear power is written `s^(a+b)/s`
to include derivative order zero without truncated natural subtraction. -/
theorem shellCovariance_uniform_weightedL1_multiPartial
    (D : InfraredShellData) (a b : ℕ) :
    ∃ Cg Cr cg cr : ℝ, 0 < Cg ∧ 0 < Cr ∧ 0 < cg ∧ 0 < cr ∧ ∀ j flavor,
      let g := fun x : ℤ × ℤ => shellMultiPartial
        (shellCovarianceInterpolation D j flavor) (a, b) (x.1, x.2)
      let r := fun x : ℤ × ℤ => shellMultiPartial
        (shellCovarianceRemainderInterpolation D j flavor) (a, b) (x.1, x.2)
      Summable (fun x : ℤ × ℤ => Real.exp ((cg / 2) * Real.sqrt
        (infraredScale D j * momentumNorm (x.1, x.2))) * ‖g x‖) ∧
      infraredWeightedL1 (infraredScale D j) cg g ≤ Cg * infraredScale D j ^ (a + b) / infraredScale D j ∧
      Summable (fun x : ℤ × ℤ => Real.exp ((cr / 2) * Real.sqrt
        (infraredScale D j * momentumNorm (x.1, x.2))) * ‖r x‖) ∧
      infraredWeightedL1 (infraredScale D j) cr r ≤ Cr * infraredScale D j ^ (a + b) := by
  obtain ⟨Ag, cg, hAg, hcg, hg⟩ := shellCovarianceInterpolation_uniform_bound_multiPartial D a b
  obtain ⟨Ar, cr, hAr, hcr, hr⟩ := shellCovarianceRemainderInterpolation_uniform_bound_multiPartial D a b
  obtain ⟨Kg, hKg, hgw⟩ := infraredWeightedL1_le_of_decay cg D.dStar.1 hcg D.dStar.property
  obtain ⟨Kr, hKr, hrw⟩ := infraredWeightedL1_le_of_decay cr D.dStar.1 hcr D.dStar.property
  refine ⟨Kg * Ag, Kr * Ar, cg, cr, by positivity, by positivity, hcg, hcr, ?_⟩
  intro j flavor
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  obtain ⟨hgs, hgb⟩ := hgw (infraredScale D j) (Ag * infraredScale D j ^ (1 + (a + b))) hs
    (infraredScale_le_dStar D j) (by positivity) _ (fun x => hg j flavor (x.1, x.2))
  obtain ⟨hrs, hrb⟩ := hrw (infraredScale D j) (Ar * infraredScale D j ^ (2 + (a + b))) hs
    (infraredScale_le_dStar D j) (by positivity) _ (fun x => hr j flavor (x.1, x.2))
  refine ⟨hgs, hgb.trans_eq ?_, hrs, hrb.trans_eq ?_⟩
  · rw [pow_add]; field_simp
  · rw [pow_add]; field_simp

end TiltedIsing.Impl.RG
