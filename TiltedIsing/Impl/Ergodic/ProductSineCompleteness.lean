-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.IntervalSineCompleteness
public import TiltedIsing.Impl.Ergodic.SpectralBessel
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

/-! # Completeness of product sine modes

Fubini and the one-dimensional odd-extension completeness theorem produce the
complete orthonormal Dirichlet sine basis required at §6.2 [`sec:transfer-criteria`].
-/

@[expose] public section

open MeasureTheory Real Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl

private theorem scalar_mode_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {v e : α → ℝ} (hv : MemLp v 2 μ) (he : MemLp e 2 μ)
    (he₂ : (∫ x, e x * e x ∂μ) = 1) :
    (∫ x, e x * v x ∂μ) ^ 2 ≤ ∫ x, v x ^ 2 ∂μ := by
  have hb := spatialModeCoefficient_sum_le μ hv (fun _ : Unit => e) (fun _ => he)
    (fun _ _ => by simpa using he₂) {()}
  simpa [spatialModeCoefficient, smul_eq_mul, Real.norm_eq_abs, sq_abs] using hb

namespace CorrectionRectangle

/-- The rectangle volume is the product of its interval volumes. -/
theorem measure_eq_prod (U : CorrectionRectangle) :
    U.measure = (volume.restrict (Ioc U.lower.1 U.upper.1)).prod
      (volume.restrict (Ioc U.lower.2 U.upper.2)) := by
  rw [measure, window, Measure.volume_eq_prod, Measure.prod_restrict]

/-- Completeness criterion for the product Dirichlet sine modes on an arbitrary rectangle. -/
theorem ae_zero_of_sineMode_moments_zero (U : CorrectionRectangle) {F : ℝ × ℝ → ℝ}
    (hF : MemLp F 2 U.measure)
    (hcoeff : ∀ j : ℕ × ℕ, (∫ z, U.sineMode j z * F z ∂U.measure) = 0) :
    F =ᵐ[U.measure] 0 := by
  let μ := volume.restrict (Ioc U.lower.1 U.upper.1)
  let ν := volume.restrict (Ioc U.lower.2 U.upper.2)
  let ex := intervalSineMode U.lower.1 U.upper.1
  let ey := intervalSineMode U.lower.2 U.upper.2
  have hm : U.measure = μ.prod ν := U.measure_eq_prod
  have hF' : MemLp F 2 (μ.prod ν) := hm ▸ hF
  have hF₁ : Integrable F (μ.prod ν) := hF'.integrable (by norm_num)
  have hF₂ : Integrable (fun z => F z ^ 2) (μ.prod ν) := hF'.integrable_sq
  have hslice : ∀ᵐ x ∂μ, MemLp (fun y => F (x, y)) 2 ν := by
    filter_upwards [hF'.aestronglyMeasurable.prodMk_left, hF₂.prod_right_ae] with x hxm hxi
    exact (memLp_two_iff_integrable_sq hxm).mpr hxi
  have hey (n : ℕ) : MemLp (ey n) 2 ν := by
    letI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    apply MemLp.of_bound (continuous_intervalSineMode _ _ _).aestronglyMeasurable
      √(2 / (U.upper.2 - U.lower.2))
    filter_upwards with y
    rw [intervalSineMode, norm_mul, Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (by simpa using abs_sin_le_one _)
  have hey₂ (n : ℕ) : (∫ y, ey n y * ey n y ∂ν) = 1 := by
    simpa [ν, ey, ← intervalIntegral.integral_of_le U.height_pos.le] using
      integral_intervalSineMode_mul _ _ U.height_pos n n
  let c := fun n x => ∫ y, ey n y * F (x, y) ∂ν
  have hprod (n : ℕ) : Integrable (fun z => ey n z.2 * F z) (μ.prod ν) := by
    apply hF₁.bdd_mul (c := √(2 / (U.upper.2 - U.lower.2)))
      (((continuous_intervalSineMode _ _ _).comp continuous_snd).aestronglyMeasurable)
    filter_upwards with z
    change ‖intervalSineMode U.lower.2 U.upper.2 n z.2‖ ≤ _
    rw [intervalSineMode, norm_mul, Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (by simpa using abs_sin_le_one _)
  have hc (n : ℕ) : MemLp (c n) 2 μ := by
    have hcm : AEStronglyMeasurable (c n) μ := (hprod n).integral_prod_left.aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hcm).mpr
    apply hF₂.integral_prod_left.mono' (hcm.pow 2)
    filter_upwards [hslice] with x hx
    change ‖c n x ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (c n x))]
    exact scalar_mode_sq_le ν hx (hey n) (hey₂ n)
  have hczero (n : ℕ) : c n =ᵐ[μ] 0 := by
    apply ae_zero_of_intervalSineMode_moments_zero U.width_pos (hc n)
    intro m
    have hint : Integrable (fun z => U.sineMode (m, n) z * F z) (μ.prod ν) := by
      exact hF₁.bdd_mul (U.continuous_sineMode (m, n)).aestronglyMeasurable
        (.of_forall (U.sineMode_bound (m, n)))
    have hh := hcoeff (m, n)
    rw [hm, integral_prod _ hint] at hh
    simp only [sineMode, mul_assoc, integral_const_mul] at hh
    simpa [c, ex, ey, μ, ← intervalIntegral.integral_of_le U.width_pos.le] using hh
  have hczeroall : ∀ᵐ x ∂μ, ∀ n : ℕ, c n x = 0 := by
    exact ae_all_iff.mpr hczero
  have hsliceszero : ∀ᵐ x ∂μ, (fun y => F (x, y)) =ᵐ[ν] 0 := by
    filter_upwards [hslice, hczeroall] with x hx hxc
    apply ae_zero_of_intervalSineMode_moments_zero U.height_pos hx
    intro n
    simpa [c, ey, ν, ← intervalIntegral.integral_of_le U.height_pos.le] using hxc n
  have henergy : (∫ z, F z ^ 2 ∂μ.prod ν) = 0 := by
    rw [integral_prod _ hF₂]
    apply integral_eq_zero_of_ae
    filter_upwards [hsliceszero] with x hx
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with y hy
    simp [hy]
  have hsq := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (F z)) hF₂).mp henergy
  rw [hm]
  filter_upwards [hsq] with z hz
  exact sq_eq_zero_iff.mp hz


/-- The orthogonal complement of the span of all sine modes is zero. -/
theorem sineLp_orthogonal_eq_bot (U : CorrectionRectangle) :
    (Submodule.span ℝ (Set.range U.sineLp))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro F hF
  have hi (j : ℕ × ℕ) : inner ℝ (U.sineLp j) F = 0 :=
    (Submodule.mem_orthogonal _ _).mp hF _ (Submodule.subset_span ⟨j, rfl⟩)
  have hc (j : ℕ × ℕ) : (∫ z, U.sineMode j z * F z ∂U.measure) = 0 := by
    have hij := hi j
    rw [L2.inner_def] at hij
    have heq : (∫ z, inner ℝ (U.sineLp j z) (F z) ∂U.measure) =
        ∫ z, U.sineMode j z * F z ∂U.measure := by
      apply integral_congr_ae
      filter_upwards [(U.memLp_sineMode j).coeFn_toLp] with z hz
      simp [sineLp, hz, mul_comm]
    exact heq.symm.trans hij
  have hz := U.ae_zero_of_sineMode_moments_zero (Lp.memLp F) hc
  change F = 0
  apply Lp.ext
  exact hz.trans (Lp.coeFn_zero ℝ 2 U.measure).symm

/-- The complete orthonormal Dirichlet sine eigenbasis of `L²(U)`, with its explicit
positive-frequency product formula. Completeness is proved by odd extension to Mathlib's
circle Fourier Hilbert basis, followed by Fubini in the two coordinates. -/
noncomputable def sineBasis (U : CorrectionRectangle) : HilbertBasis (ℕ × ℕ) ℝ (Lp ℝ 2 U.measure) :=
  HilbertBasis.mkOfOrthogonalEqBot U.orthonormal_sineLp U.sineLp_orthogonal_eq_bot

/-- The Hilbert basis vectors are precisely the previously specified explicit sine modes. -/
@[simp]
theorem sineBasis_apply (U : CorrectionRectangle) (j : ℕ × ℕ) :
    U.sineBasis j = U.sineLp j := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) j

/-- Coefficients in the complete basis are the ordinary sine integrals. -/
theorem sineBasis_repr (U : CorrectionRectangle) (F : Lp ℝ 2 U.measure) (j : ℕ × ℕ) :
    U.sineBasis.repr F j = ∫ z, U.sineMode j z * F z ∂U.measure := by
  rw [HilbertBasis.repr_apply_apply, sineBasis_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(U.memLp_sineMode j).coeFn_toLp] with z hz
  simp [sineLp, hz, mul_comm]

end CorrectionRectangle


end TiltedIsing.Impl
