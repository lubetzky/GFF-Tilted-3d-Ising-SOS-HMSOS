-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedFourierBound
public import TiltedIsing.Impl.RG.JetKernelLowJetProduct
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Fourier integration of the retained low fields -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- Integrating the signed retained Fourier test gives the actual product of low
jets on the positions selected by the datum. The kernel (F) is already the
position coefficient, including any source subtraction or Wick factor
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedLowPairing_eq_integral_of_summable
    {X : Type*} [Countable X] {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R n) (a : Fin n → JetLeg) (y : X → Fin n → ℤ × ℤ)
    (F : X → ℂ) (hF : Summable fun x => ‖F x‖) :
    let μ := Measure.pi (fun i => (φ i (a i).1).spectralMeasure)
    let D (q : Fin n → ℂ) := ∏ i, ((φ i (a i).1).jet (a i).2).density (q i)
    (∑' x, F x * ∏ i, φ.jetValue i (a i) (y x i)) =
      ∫ q, (∑' x, F x * Complex.exp (Complex.I *
        (sourceRGRetainedTestAngle (fun i => (a i, y x i)) q : ℂ))) * D q ∂μ := by
  intro μ D
  let (i : Fin n) : IsFiniteMeasure (φ i (a i).1).spectralMeasure :=
    (φ i (a i).1).finite
  let P (x : X) (q : Fin n → ℂ) :=
    Complex.exp (Complex.I * (sourceRGRetainedTestAngle (fun i => (a i, y x i)) q : ℂ))
  have hP (x : X) (q : Fin n → ℂ) : ‖P x q‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hPc (x : X) : Continuous (P x) := by
    unfold P sourceRGRetainedTestAngle
    fun_prop
  have hD : Integrable D μ := by
    apply Integrable.fintype_prod
      (f := fun i : Fin n => ((φ i (a i).1).jet (a i).2).density)
    intro i
    have h := ((φ i (a i).1).jet (a i).2).density_integrable
    rwa [JetLowFunction.jet_spectralMeasure] at h
  let G (x : X) (q : Fin n → ℂ) := F x * P x q * D q
  have hG (x : X) : Integrable (G x) μ := by
    apply (hD.norm.const_mul ‖F x‖).mono'
      (((hPc x).aestronglyMeasurable.const_mul (F x)).mul hD.aestronglyMeasurable) _
    filter_upwards with q
    change ‖G x q‖ ≤ ‖F x‖ * ‖D q‖
    simp only [G, norm_mul, hP, mul_one, le_refl]
  have hm : Summable fun x => ∫ q, ‖G x q‖ ∂μ := by
    simpa only [G, norm_mul, hP, mul_one, integral_const_mul] using
      hF.mul_right (∫ q, ‖D q‖ ∂μ)
  have hprod (x : X) : (∏ i, φ.jetValue i (a i) (y x i)) =
      ∫ q, P x q * D q ∂μ := by
    rw [JetLowFamily.jetValue_prod_eq_integral]
    apply integral_congr_ae
    filter_upwards with q
    simp only [P, D, sourceRGRetainedTestAngle, jetShellSite, Complex.ofReal_sum,
      Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, JetLowFunction.jet_density]
  calc
    _ = ∑' x, ∫ q, G x q ∂μ := by
      apply tsum_congr
      intro x
      rw [hprod, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun q => (mul_assoc _ _ _).symm)
    _ = ∫ q, ∑' x, G x q ∂μ := by
      exact integral_tsum_of_summable_integral_norm hG hm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with q
      exact tsum_mul_right

end TiltedIsing.Impl.RG
