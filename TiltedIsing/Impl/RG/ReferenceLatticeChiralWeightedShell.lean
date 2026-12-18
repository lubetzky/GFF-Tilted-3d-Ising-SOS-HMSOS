-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralFarEnvelopeBounds
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import TiltedIsing.Impl.RG.ReferenceLatticeShellPositionBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Spatial weights for the intermediate shells, -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The squared mass of the periodized envelope at inverse length `s`
decays as `s⁻²` for `s ≥ 1`, uniformly on compact shape families. -/
theorem referenceLatticeChiralFarEnvelope_scaled_sq_mass
    (a : ℝ) (ha : 0 < a) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ S ∈ K, S.det ≠ 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ (hB : (t • S).det ≠ 0) (s : ℝ), 1 ≤ s → ∀ y : ℝ × ℝ,
        (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • S) hB),
          referenceLatticeChiralFarEnvelope (t • S) (a * Real.sqrt s) (x - y) ^ 2) ≤
          C * ENNReal.ofReal (s ^ 2)⁻¹ := by
  obtain ⟨P, hP, hpt⟩ := referenceLatticeChiralFarEnvelope_compact_le a ha K hK hdet
  obtain ⟨L, hL, hmass⟩ := referenceLatticeChiralFarEnvelope_translated_mass a ha
  let μ : Measure (ℝ × ℝ) := volume
  let f := fun x : ℝ × ℝ => ENNReal.ofReal (Real.exp (-a * Real.sqrt (momentumNorm x)))
  have hf : Measurable f := by unfold f momentumNorm; fun_prop
  have hL' : (∫⁻ x, f x ∂μ) = L := by
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    have hI : I.det ≠ 0 := by simp [I]
    have h := referenceLatticePeriod_lintegral_reflected_images_sub I hI f hf 0
    exact h.symm.trans (hmass I hI 0)
  refine ⟨P * L, ENNReal.mul_lt_top hP hL, ?_⟩
  intro S hS t ht hB s hs y
  let B := t • S
  let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
  let E := fun x => referenceLatticeChiralFarEnvelope B (a * Real.sqrt s) (x - y)
  have hpos : 0 < s := by linarith
  have hE : Measurable E :=
    (referenceLatticeChiralFarEnvelope_measurable B _).comp (measurable_id.sub measurable_const)
  have hbound (x : ℝ × ℝ) : E x ≤ P := by
    refine (ENNReal.tsum_le_tsum (g := fun n : ℤ × ℤ =>
      ENNReal.ofReal (Real.exp (-a * Real.sqrt
        (momentumNorm (-(x - y) + referenceLatticePeriodHom B n))))) (fun n => ?_)).trans
      (hpt S hS t ht (x - y))
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hs' : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
    have hh : 0 ≤ a * Real.sqrt (momentumNorm (-(x - y) + referenceLatticePeriodHom B n)) :=
      by positivity
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hs')]
  have hsmeas : Measurable (fun x : ℝ × ℝ => s • x) := measurable_const_smul _
  have hscale (x : ℝ × ℝ) :
      ENNReal.ofReal (Real.exp (-(a * Real.sqrt s) * Real.sqrt (momentumNorm x))) =
      f (s • x) := by
    have hn : momentumNorm (s • x) = s * momentumNorm x :=
      momentumNorm_scale x s hpos
    rw [show f (s • x) = ENNReal.ofReal (Real.exp (-a * Real.sqrt (momentumNorm (s • x)))) by rfl,
      hn, Real.sqrt_mul hpos.le]
    congr 2
    ring
  let g := fun x : ℝ × ℝ =>
    ENNReal.ofReal (Real.exp (-(a * Real.sqrt s) * Real.sqrt (momentumNorm x)))
  have hg : Measurable g := by unfold g momentumNorm; fun_prop
  have hES : (∫⁻ x in D, E x) = ENNReal.ofReal (s ^ 2)⁻¹ * L := by
    change (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      ∑' n : ℤ × ℤ, g (-(x - y) + referenceLatticePeriodHom B n)) = _
    rw [referenceLatticePeriod_lintegral_reflected_images_sub B hB g hg y]
    dsimp only [g]
    simp_rw [hscale]
    rw [← lintegral_map hf hsmeas, Measure.map_addHaar_smul μ hpos.ne', lintegral_smul_measure,
      smul_eq_mul, hL']
    simp [abs_of_nonneg (by positivity : 0 ≤ (s ^ 2)⁻¹)]
  change (∫⁻ x in D, E x ^ 2) ≤ _
  calc
    _ ≤ ∫⁻ x in D, E x * P := by
      apply lintegral_mono
      intro x
      change E x ^ 2 ≤ E x * P
      rw [pow_two]
      gcongr
      exact hbound x
    _ = (∫⁻ x in D, E x) * P := lintegral_mul_const _ hE
    _ = _ := by rw [hES]; ac_rfl

private theorem sqrt_momentumNorm_add_le (x y : ℝ × ℝ) :
    Real.sqrt (momentumNorm (x + y)) ≤
      Real.sqrt (momentumNorm x) + Real.sqrt (momentumNorm y) := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (momentumNorm_nonneg _)]
  have h := firstIntegration_momentumNorm_add_le x y
  nlinarith [Real.sq_sqrt (momentumNorm_nonneg x), Real.sq_sqrt (momentumNorm_nonneg y),
    mul_nonneg (Real.sqrt_nonneg (momentumNorm x)) (Real.sqrt_nonneg (momentumNorm y))]

/-- In a shell of scale `s = 2^h ≥ 1`, a periodized localization weight
centered within distance `d` of the source can be factored out of the
kernel, retaining an envelope at the shell scale. -/
theorem referenceLatticeChiralShell_weighted_enorm_le
    (χ : ReferenceLatticeProfile) (d : ℝ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B : Matrix (Fin 2) (Fin 2) ℝ, ∀ h : ℤ, 0 ≤ h → ∀ (ω : Bool) (x y z : ℝ × ℝ),
      momentumNorm (z - y) ≤ d →
        ‖referenceLatticeTorusShellImageKernel χ B h ω (x - y)‖ₑ ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ h) *
            referenceLatticeChiralFarEnvelope B a (x - z) *
            referenceLatticeChiralFarEnvelope B (a * Real.sqrt ((2 : ℝ) ^ h)) (x - y) := by
  obtain ⟨C₀, c, hC₀, hc, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  let a := c / 2
  let C := C₀ * Real.exp (a * Real.sqrt d)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a, C, ha, by dsimp [C]; positivity, ?_⟩
  intro B h hh ω x y z hz
  let s : ℝ := (2 : ℝ) ^ h
  let U := fun n : ℤ × ℤ => -(x - y) + referenceLatticePeriodHom B n
  let W := fun n : ℤ × ℤ => -(x - z) + referenceLatticePeriodHom B n
  let F := shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω)
  let P := referenceLatticeChiralFarEnvelope B a (x - z)
  change ‖∑' n : ℤ × ℤ, referenceDensityTorusImageSign n * F (U n)‖ₑ ≤ _
  change _ ≤ ENNReal.ofReal (C * s) * P *
    ∑' n : ℤ × ℤ, ENNReal.ofReal (Real.exp (-(a * Real.sqrt s) * Real.sqrt (momentumNorm (U n))))
  rw [← ENNReal.tsum_mul_left]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun n => ?_)
  rw [enorm_mul, ← ofReal_norm (referenceDensityTorusImageSign n),
    referenceLattice_imageSign_norm, ENNReal.ofReal_one, one_mul]
  have hP : ENNReal.ofReal (Real.exp (-a * Real.sqrt (momentumNorm (W n)))) ≤ P :=
    ENNReal.le_tsum (f := fun n => ENNReal.ofReal (Real.exp (-a * Real.sqrt (momentumNorm (W n))))) n
  refine le_trans (b := ENNReal.ofReal (C * s) *
    ENNReal.ofReal (Real.exp (-a * Real.sqrt (momentumNorm (W n)))) *
    ENNReal.ofReal (Real.exp (-(a * Real.sqrt s) * Real.sqrt (momentumNorm (U n))))) ?_ ?_
  swap
  · gcongr
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : 1 ≤ Real.sqrt s := by
    have hs₁ : 1 ≤ s := one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) hh
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hs₁
  have heq : W n = U n + (z - y) := by dsimp [U, W]; abel
  have hw : Real.sqrt (momentumNorm (W n)) ≤
      Real.sqrt (momentumNorm (U n)) + Real.sqrt d := by
    rw [heq]
    exact (sqrt_momentumNorm_add_le _ _).trans
      (add_le_add_right (Real.sqrt_le_sqrt hz) _)
  have he : Real.exp (-c * Real.sqrt (s * momentumNorm (U n))) ≤
      Real.exp (a * Real.sqrt d - a * Real.sqrt (momentumNorm (W n)) -
        (a * Real.sqrt s) * Real.sqrt (momentumNorm (U n))) := by
    apply Real.exp_le_exp.mpr
    rw [Real.sqrt_mul hs.le]
    have hc' : c = 2 * a := by dsimp [a]; ring
    rw [hc']
    have haU : 0 ≤ a * Real.sqrt (momentumNorm (U n)) := by positivity
    nlinarith [mul_nonneg haU (sub_nonneg.mpr hs'),
      mul_le_mul_of_nonneg_left hw ha.le]
  calc
    _ ≤ C₀ * s * Real.exp (-c * Real.sqrt (s * momentumNorm (U n))) := hdec h ω (U n)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C₀ * s)).trans_eq ?_
      rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, Real.exp_sub, div_eq_mul_inv,
        ← Real.exp_neg]
      dsimp [C]
      ring_nf

end TiltedIsing.Impl.RG
