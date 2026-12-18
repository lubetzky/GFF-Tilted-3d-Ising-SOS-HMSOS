-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.V2.LocalFieldFourier
import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace

open MeasureTheory Filter
open scoped ENNReal SchwartzMap

namespace TiltedIsing.V2

/-- The Schur bound for synthesis from a discrete array into plane (L^2). -/
private theorem norm_toLp_le_of_hasSum_kernel {ι : Type*} [Countable ι]
    (F : 𝓢(Plane, ℂ)) (a : ι → ℂ) (N : ℝ) (hN : 0 ≤ N)
    (ha : HasSum (fun m ↦ ‖a m‖ ^ 2) (N ^ 2))
    (K : Plane → ι → ℂ) (k : Plane → ι → ℝ) (hK : ∀ ξ m, ‖K ξ m‖ ≤ k ξ m)
    (hk : ∀ m, Measurable fun ξ ↦ k ξ m) (R D : ℝ) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hrow : ∀ ξ (t : Finset ι), ∑ m ∈ t, k ξ m ≤ R)
    (hcol : ∀ m, (∫⁻ ξ, ENNReal.ofReal (k ξ m)) ≤ ENNReal.ofReal D)
    (hF : ∀ ξ, HasSum (fun m ↦ K ξ m * a m) (F ξ)) :
    ‖F.toLp 2‖ ≤ Real.sqrt (R * D) * N := by
  have hk0 (ξ : Plane) (m : ι) : 0 ≤ k ξ m := (norm_nonneg _).trans (hK ξ m)
  have hpoint (ξ : Plane) : ENNReal.ofReal (‖F ξ‖ ^ 2) ≤
      ENNReal.ofReal R * ∑' m, ENNReal.ofReal (k ξ m * ‖a m‖ ^ 2) := by
    apply le_of_tendsto' ((ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).continuousAt.tendsto.comp
      (hF ξ))
    intro t
    have htri := norm_sum_le t (fun m ↦ K ξ m * a m)
    simp only [norm_mul] at htri
    have htri' : ‖∑ m ∈ t, K ξ m * a m‖ ≤ ∑ m ∈ t, k ξ m * ‖a m‖ :=
      htri.trans (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hK ξ m) (norm_nonneg _))
    have hsq := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t
      (f := k ξ) (g := fun m ↦ k ξ m * ‖a m‖ ^ 2) (r := fun m ↦ k ξ m * ‖a m‖)
      (fun m _ ↦ hk0 ξ m) (fun m _ ↦ mul_nonneg (hk0 ξ m) (sq_nonneg _))
      (fun m _ ↦ by rw [mul_pow, pow_two (k ξ m), mul_assoc])
    have hbound := (pow_le_pow_left₀ (norm_nonneg _) htri' 2).trans (hsq.trans
      (mul_le_mul_of_nonneg_right (hrow ξ t) (Finset.sum_nonneg fun m _ ↦
        mul_nonneg (hk0 ξ m) (sq_nonneg _))))
    refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
    rw [ENNReal.ofReal_mul hR,
      ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ mul_nonneg (hk0 ξ m) (sq_nonneg _))]
    gcongr
    exact ENNReal.sum_le_tsum t
  have hmeas (m : ι) : Measurable fun ξ ↦ ENNReal.ofReal (k ξ m * ‖a m‖ ^ 2) :=
    ((hk m).mul_const _).ennreal_ofReal
  have hcol' (m : ι) :
      (∫⁻ ξ, ENNReal.ofReal (k ξ m * ‖a m‖ ^ 2)) ≤
        ENNReal.ofReal D * ENNReal.ofReal (‖a m‖ ^ 2) := by
    simp_rw [ENNReal.ofReal_mul (hk0 _ m)]
    rw [lintegral_mul_const _ (hk m).ennreal_ofReal]
    exact mul_le_mul' (hcol m) le_rfl
  have hbound : (∫⁻ ξ, ENNReal.ofReal (‖F ξ‖ ^ 2)) ≤ ENNReal.ofReal (R * D * N ^ 2) := by
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_const_mul _ (Measurable.tsum hmeas),
      lintegral_tsum (fun m ↦ (hmeas m).aemeasurable),
      ENNReal.ofReal_mul (mul_nonneg hR hD), ENNReal.ofReal_mul hR, mul_assoc,
      ← ha.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ha.summable]
    gcongr
    exact (ENNReal.tsum_le_tsum hcol').trans_eq ENNReal.tsum_mul_left
  have hnorm : ENNReal.ofReal (‖F.toLp 2‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (‖F ξ‖ ^ 2) := by
    rw [SchwartzMap.norm_toLp, lpNorm_sq_eq_integral (F.memLp 2 volume)]
    exact ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (F.continuous.aestronglyMeasurable)).mp (F.memLp 2 volume))
      (.of_forall fun _ ↦ sq_nonneg _)
  rw [← hnorm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hbound
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hN)).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hR hD)]
  exact hbound

end TiltedIsing.V2
