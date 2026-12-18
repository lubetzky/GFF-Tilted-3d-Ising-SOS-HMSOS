-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
public import TiltedIsing.Impl.RG.JetKernelLowForm
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLowPairing
import TiltedIsing.Impl.RG.JetKernelLowFormFourier

/-! # Low-field tests of the sampled bilinear trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open scoped InnerProductSpace

/-- At fixed field labels the complete bilinear symbol pairs with the
product of the two spectral measures. The finite derivative sum sits
inside the integral. -/
theorem sourceBilinear_test_eq_integral_symbol
    {r : ℝ} (φ : JetLowFamily r 2) (a : Fin 2 → Fin 4)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ)
    (hK : ∀ m, Summable fun x => ‖K m x‖) :
    let μi (i : Fin 2) := (φ i (a i)).spectralMeasure
    let F (q : Fin 2 → ℂ) := sourceBilinearSymbol a K (fun i => ((q i).re, (q i).im)) *
      (∏ i, (φ i (a i)).density (q i))
    Integrable F (Measure.pi μi) ∧
      (∑ m : Fin 2 → JetMultiIndex, ∑' x, K m x * ∏ i, φ.jetValue i (a i, m i) (x i)) =
        ∫ q, F q ∂Measure.pi μi := by
  intro μi F
  let (i : Fin 2) : IsFiniteMeasure (μi i) := (φ i (a i)).finite
  let μ := Measure.pi μi
  let density (q : Fin 2 → ℂ) := ∏ i, (φ i (a i)).density (q i)
  let leg (m : Fin 2 → JetMultiIndex) (i : Fin 2) : JetLeg := (a i, m i)
  let jet (m : Fin 2 → JetMultiIndex) (q : Fin 2 → ℂ) :=
    ∏ i, jetLegMultiplier (a i) (m i) ((q i).re, (q i).im)
  let phase (x : Fin 2 → ℤ × ℤ) (q : Fin 2 → ℂ) :=
    jetSymbolPhase a (fun i => ((q i).re, (q i).im)) x
  let row (m : Fin 2 → JetMultiIndex) (q : Fin 2 → ℂ) :=
    (∑' x, K m x * phase x q) * (jet m q * density q)
  have hPhase (m : Fin 2 → JetMultiIndex) (x : Fin 2 → ℤ × ℤ) (q : Fin 2 → ℂ) :
      Complex.exp (Complex.I * (sourceRGRetainedTestAngle (fun i => (leg m i, x i)) q : ℂ)) =
        phase x q := by
    have hcoord (z : ℂ) (y : ℤ × ℤ) :
        inner ℝ z (jetShellSite y) = momentumPairing (z.re, z.im) (rgIntegerDisplacement y) := by
      simp only [jetShellSite, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        momentumPairing, sourceMomentumDot, rgIntegerDisplacement]
      ring
    simp only [phase, jetSymbolPhase, sourceRGRetainedTestAngle, leg, hcoord, Complex.ofReal_sum, Complex.ofReal_mul]
  have hIntegrable (m : Fin 2 → JetMultiIndex) : Integrable (row m) μ := by
    let E (q : Fin 2 → ℂ) := ∏ i, ((φ i (a i)).jet (m i)).density (q i)
    have hE : Integrable E μ := by
      apply Integrable.fintype_prod (f := fun i : Fin 2 => ((φ i (a i)).jet (m i)).density)
      intro i
      have h := ((φ i (a i)).jet (m i)).density_integrable
      rwa [JetLowFunction.jet_spectralMeasure] at h
    have h : Integrable (fun q => ∑' x, K m x * (phase x q * E q)) μ := by
      refine jetKernel_relative_integrable (K m) (hK m) μ _ ?_ _ hE.norm ?_
      · intro x
        have hp : Continuous (phase x) := by
          unfold phase jetSymbolPhase momentumPairing
          fun_prop
        exact hp.aestronglyMeasurable.mul hE.aestronglyMeasurable
      · intro x
        exact Filter.Eventually.of_forall fun q => by
          simp only [phase, jetSymbolPhase, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
            norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]
    convert h using 1
    funext q
    have he : E q = jet m q * density q := by
      simp only [E, jet, density, JetLowFunction.jet_density, Finset.prod_mul_distrib]
    simp only [← mul_assoc, tsum_mul_right, he, row]
  have hRow (m : Fin 2 → JetMultiIndex) :
      (∑' x, K m x * ∏ i, φ.jetValue i (a i, m i) (x i)) = ∫ q, row m q ∂μ := by
    have h := sourceRGRetainedLowPairing_eq_integral_of_summable φ (leg m) id (K m) (hK m)
    dsimp only [leg, id_eq] at h
    rw [h]
    apply integral_congr_ae
    filter_upwards with q
    have hphase (x : Fin 2 → ℤ × ℤ) :
        Complex.exp (Complex.I * (sourceRGRetainedTestAngle (fun i => ((a i, m i), x i)) q : ℂ)) =
          phase x q := hPhase m x q
    simp only [row, hphase, jet, density, JetLowFunction.jet_density, Finset.prod_mul_distrib]
  have hSum (q : Fin 2 → ℂ) : (∑ m, row m q) = F q := by
    simp only [F, sourceBilinearSymbol, row, phase, jet, jetWordMultiplier,
      Finset.sum_mul, mul_assoc, density]
  refine ⟨(integrable_finsetSum _ (fun m _ => hIntegrable m)).congr
      (Filter.Eventually.of_forall hSum), ?_⟩
  simp_rw [hRow]
  rw [← integral_finsetSum _ (fun m _ => hIntegrable m)]
  exact integral_congr_ae (Filter.Eventually.of_forall hSum)

/-- A symbol that subtracts the full local coefficient gives the centered
bilinear pairing on the same spectral support. -/
theorem sourceBilinear_test_eq_centered_of_sub_symbol
    {r : ℝ} {S : Set ℂ} (φ : JetLowFamily r 2) (a : Fin 2 → Fin 4)
    (hφ : ∀ i, ∀ᵐ q ∂(φ i (a i)).spectralMeasure, q ∈ S)
    (K R : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ)
    (hK : ∀ m, Summable fun x => ‖K m x‖) (hR : ∀ m, Summable fun x => ‖R m x‖)
    (hSymbol : ∀ q : Fin 2 → ℂ, (∀ i, q i ∈ S) →
      sourceBilinearSymbol a R (fun i => ((q i).re, (q i).im)) =
        sourceBilinearSymbol a K (fun i => ((q i).re, (q i).im)) -
          ∑' x, K (fun _ => JetMultiIndex.zero) x) :
    (∑ m : Fin 2 → JetMultiIndex, ∑' x, R m x * ∏ i, φ.jetValue i (a i, m i) (x i)) =
      (∑ m : Fin 2 → JetMultiIndex, ∑' x, K m x * ∏ i, φ.jetValue i (a i, m i) (x i)) -
        (∑' x, K (fun _ => JetMultiIndex.zero) x) * ∏ i, φ.jetValue i (a i, JetMultiIndex.zero) 0 := by
  let μi (i : Fin 2) := (φ i (a i)).spectralMeasure
  let (i : Fin 2) : IsFiniteMeasure (μi i) := (φ i (a i)).finite
  let μ := Measure.pi μi
  let density (q : Fin 2 → ℂ) := ∏ i, (φ i (a i)).density (q i)
  let c := ∑' x, K (fun _ => JetMultiIndex.zero) x
  have hDensity : Integrable density μ :=
    Integrable.fintype_prod (fun i => (φ i (a i)).density_integrable)
  have hAtZero : (∏ i, φ.jetValue i (a i, JetMultiIndex.zero) 0) = ∫ q, density q ∂μ := by
    rw [JetLowFamily.jetValue_prod_eq_integral]
    apply integral_congr_ae
    filter_upwards with q
    simp [density]
  have hSupp : ∀ᵐ q ∂μ, ∀ i, q i ∈ S := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval μi i).ae (hφ i)
  obtain ⟨hI, hInt⟩ := sourceBilinear_test_eq_integral_symbol φ a K hK
  rw [(sourceBilinear_test_eq_integral_symbol φ a R hR).2, hInt, hAtZero, ← integral_const_mul,
    ← integral_sub hI (hDensity.const_mul c)]
  apply integral_congr_ae
  filter_upwards [hSupp] with q hq
  rw [hSymbol q hq]
  exact sub_mul _ _ _

end TiltedIsing.Impl.RG.Packet3
