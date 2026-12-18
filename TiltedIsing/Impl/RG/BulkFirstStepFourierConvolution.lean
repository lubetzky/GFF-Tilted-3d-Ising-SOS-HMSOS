-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalCutoff
public import TiltedIsing.Impl.RG.FirstParametersProfile
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Lattice convolution against the actual slow multiplier

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The Fourier interchanges below require absolute
summability, rather than treating a conditionally convergent convolution
as a field substitution. These are internal reconstruction lemmas.
-/

@[expose] public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The inverse-transform character in the source's momentum convention. -/
noncomputable def firstBulkCharacter (k : ℝ × ℝ) (x : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * ((k.1*x.1+k.2*x.2 : ℝ) : ℂ))

@[simp] theorem firstBulkCharacter_norm (k : ℝ × ℝ) (x : ℤ × ℤ) :
    ‖firstBulkCharacter k x‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal _

theorem firstBulkCharacter_sub (k : ℝ × ℝ) (x y : ℤ × ℤ) :
    firstBulkCharacter k (x-y) = firstBulkCharacter k x * firstBulkCharacter k (-y) := by
  unfold firstBulkCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg]
  push_cast
  ring

/-- Integrable inverse-transform integrands, including the sharp
Brillouin-square restriction used in `normalizedFourierInverse`. -/
theorem firstBulkFourierIntegrand_integrable
    {m : ℝ × ℝ → ℂ}
    (hm : IntegrableOn m momentumSquare (volume.prod volume)) (x : ℤ × ℤ) :
    Integrable (momentumSquare.indicator (fun k => m k*firstBulkCharacter k x))
      (volume.prod volume) := by
  apply (integrable_indicator_iff (isCompact_Icc.prod isCompact_Icc).measurableSet).2
  apply hm.norm.mono'
    (hm.aestronglyMeasurable.mul (by fun_prop [firstBulkCharacter]))
  filter_upwards [] with k
  simp [norm_mul,firstBulkCharacter_norm]

/-- An absolutely summable lattice convolution is Fourier multiplication.
The multiplier identification is required only a.e. in the momentum
square; singularities on the two Fermi points are allowed. -/
theorem firstBulkFourier_convolution
    (a : (ℤ × ℤ) → ℂ) (m f : ℝ × ℝ → ℂ)
    (ha : Summable (fun z => ‖a z‖))
    (hm : IntegrableOn m momentumSquare (volume.prod volume))
    (hf : ∀ᵐ k ∂((volume.prod volume).restrict momentumSquare),
      HasSum (fun z => a z*firstBulkCharacter k (-z)) (f k))
    (x : ℤ × ℤ) :
    HasSum (fun z => a z*normalizedFourierInverse m (x-z))
      (normalizedFourierInverse (fun k => m k*f k) x) := by
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let F := fun z : ℤ × ℤ => momentumSquare.indicator
    (fun k => a z*(m k*firstBulkCharacter k (x-z)))
  let G := momentumSquare.indicator
    (fun k => m k*f k*firstBulkCharacter k x)
  let B := momentumSquare.indicator (fun k => ‖m k‖)
  have hB : Integrable B μ := by
    exact (integrable_indicator_iff (isCompact_Icc.prod isCompact_Icc).measurableSet).2 hm.norm
  have hmeas (z : ℤ × ℤ) : AEStronglyMeasurable (F z) μ := by
    have h := (firstBulkFourierIntegrand_integrable hm (x-z)).const_mul (a z)
    have heq : F z = fun k => a z * momentumSquare.indicator
        (fun k => m k*firstBulkCharacter k (x-z)) k := by
      funext k
      by_cases hk : k ∈ momentumSquare <;> simp [F,hk]
    rw [heq]
    exact h.aestronglyMeasurable
  have hb (z : ℤ × ℤ) : ∀ᵐ k ∂μ, ‖F z k‖ ≤ ‖a z‖*B k := by
    filter_upwards [] with k
    by_cases hk : k ∈ momentumSquare
    · simp [F,B,hk]
    · simp [F,B,hk]
  have hbs : ∀ᵐ k ∂μ, Summable (fun z => ‖a z‖*B k) :=
    Filter.Eventually.of_forall (fun k => ha.mul_right (B k))
  have hbi : Integrable (fun k => ∑' z, ‖a z‖*B k) μ := by
    simp_rw [tsum_mul_right]
    exact hB.const_mul _
  have hlim : ∀ᵐ k ∂μ, HasSum (fun z => F z k) (G k) := by
    have hf' := (ae_restrict_iff' (isCompact_Icc.prod isCompact_Icc).measurableSet).mp hf
    filter_upwards [hf'] with k hk
    by_cases hmem : k ∈ momentumSquare
    · have hh := ((hk hmem).mul_left (m k*firstBulkCharacter k x))
      convert hh using 1
      · ext z
        simp only [F,Set.indicator_of_mem hmem,firstBulkCharacter_sub]
        ring
      · simp only [G,Set.indicator_of_mem hmem]
        ring
    · simp [F,G,hmem,hasSum_zero]
  have h := hasSum_integral_of_dominated_convergence
    (fun z k => ‖a z‖*B k) hmeas hb hbs hbi hlim
  have he (z : ℤ × ℤ) : (∫ k, F z k ∂μ) =
      a z*(∫ k, momentumSquare.indicator (fun k => m k*firstBulkCharacter k (x-z)) k ∂μ) := by
    rw [← integral_const_mul]
    congr 1
    ext k
    by_cases hk : k ∈ momentumSquare <;> simp [F,hk]
  simp_rw [he] at h
  have hh := h.mul_left (((2*Real.pi)^2 : ℝ)⁻¹ : ℂ)
  convert hh using 1
  · ext z
    simp only [normalizedFourierInverse,Complex.real_smul,
      firstBulkCharacter,Set.indicator,Complex.ofReal_inv]
    ring
  · simp [normalizedFourierInverse,Complex.real_smul,G,μ,firstBulkCharacter,Set.indicator]

/-- The slow multiplier is genuinely integrable at its simple Fermi zeros. -/
theorem firstBulkSlowMultiplier_integrable (D : FirstIntegrationCutoff) :
    IntegrableOn (firstIntegrationSlowMultiplier D) momentumSquare (volume.prod volume) := by
  have hchi : Continuous D.chi := D.chi_smooth.continuous
  have hm : Measurable (firstIntegrationSlowMultiplier D) := by
    fun_prop [firstIntegrationSlowMultiplier,kasteleynSymbol]
  apply (kasteleynReciprocal_integrableOn_momentumSquare D.weights).norm.mono'
    hm.aestronglyMeasurable
  filter_upwards [] with k
  change ‖(D.chi k : ℂ)/kasteleynSymbol D.weights k‖ ≤ _
  rw [div_eq_mul_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (D.chi_range k).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (D.chi_range k).2

/-- External plateau multiplication preserves the actual singular slow
multiplier, including the totalized values at its zeros. -/
theorem firstBulkExternal_mul_slow (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (k : ℝ × ℝ) :
    firstIntegrationSlowMultiplier D k *
      firstIntegrationExternalCutoffSymbol D.weights ζ.toFun (2*D.d.1) k =
      firstIntegrationSlowMultiplier D k := by
  have h := firstIntegrationExternalCutoffSymbol_mul_chi D ζ.plateau ζ.support hsep k
  unfold firstIntegrationSlowMultiplier
  rw [div_mul_eq_mul_div,mul_comm (D.chi k : ℂ),h]

end TiltedIsing.Impl.RG
