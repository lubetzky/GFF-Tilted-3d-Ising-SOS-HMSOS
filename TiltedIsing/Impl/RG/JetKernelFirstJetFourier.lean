-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowFourierCutoff
public import TiltedIsing.Impl.RG.JetKernelLowJetSpectrum
import Mathlib.Tactic

/-!
# Fourier multipliers of arbitrary summable first-family jets

This module provides ingredients for summation by parts and for the pairing lemma. The derivative multiplier is proved
by an absolutely convergent smooth-filter convolution on the actual
low function, without a smooth Lebesgue-density assumption.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Coordinate derivative polynomial in the signed spectral momentum. -/
@[expose] noncomputable def jetDerivativePolynomial (m : JetMultiIndex) (q : ℝ × ℝ) : ℂ :=
  ∏ a : Fin 2, (Complex.I * (jetMomentumCoordinate q a : ℂ)) ^ m.val a

/-- The signed momentum polynomial is smooth on the whole chart. -/
theorem jetDerivativePolynomial_contDiff (m : JetMultiIndex) :
    ContDiff ℝ ∞ (jetDerivativePolynomial m) := by
  apply contDiff_prod
  intro a _
  have hc : ContDiff ℝ ∞ (fun q : ℝ × ℝ => jetMomentumCoordinate q a) := by
    fin_cases a
    · exact contDiff_fst
    · exact contDiff_snd
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hc)).pow _

/-- The polynomial in signed coordinates is the actual leg
multiplier, including the opposite white Fourier sign. -/
theorem jetDerivativePolynomial_signed (α : Fin 4) (m : JetMultiIndex) (q : ℂ) :
    jetDerivativePolynomial m (jetSignedCoordinates α q) =
      jetLegMultiplier α m (q.re, q.im) := by
  unfold jetDerivativePolynomial jetLegMultiplier
  apply Finset.prod_congr rfl
  intro a _
  fin_cases a <;> simp [jetMomentumCoordinate, jetSignedCoordinates]

/-- The Fourier series of an actual first-family jet has its exact
polynomial multiplier on the full central chart. Only the original
field's lattice L1 mass is needed; singular spectra are included. -/
theorem JetLowFunction.jet_latticeFourier
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α) (hR : 0 < R) (hRπ : R < Real.pi)
    (hφ : Summable (fun x : ℤ × ℤ => ‖φ.latticeValue x‖))
    (m : JetMultiIndex) (q : ℝ × ℝ) (hq : ‖q‖ ≤ Real.pi) :
    jetLatticeFourier (φ.jet m).latticeValue q =
      jetDerivativePolynomial m q * jetLatticeFourier φ.latticeValue q := by
  obtain ⟨u, hRu, hu⟩ := exists_between hRπ
  obtain ⟨χ, hχ, hχz, hχone, _⟩ := jetLow_smoothCutoff R u hR hRu hu
  have hone : ∀ᵐ z ∂φ.spectralMeasure, χ (jetSignedCoordinates α z) = 1 := by
    filter_upwards [φ.support] with z hz
    apply hχone
    rwa [jetSignedCoordinates_euclidean_norm]
  let f := fun k : ℝ × ℝ => χ k * jetDerivativePolynomial m k
  have hf : ContDiff ℝ ∞ f := hχ.mul (jetDerivativePolynomial_contDiff m)
  have hfz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0 := by
    intro x hx
    change infraredUnitChart χ x * _ = 0
    rw [hχz x hx, zero_mul]
  let B := fun x : ℤ × ℤ => shellInverseFourierInterpolation f (rgIntegerDisplacement x)
  have he (a : ℤ × ℤ) : (∑' y : ℤ × ℤ, B (a - y) * φ.latticeValue y) =
      (φ.jet m).latticeValue a := by
    have hh := ((finTwoArrowEquiv ℤ).hasSum_iff
      (f := fun y : ℤ × ℤ => shellInverseFourierInterpolation f
        (((a.1 : ℝ), (a.2 : ℝ)) - rgIntegerDisplacement y) * φ.latticeValue y)).mp
      (φ.smoothFilter_hasSum hRπ.le f hf hfz (⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ))
    have hv : (∫ z, f (jetSignedCoordinates α z) *
        Complex.exp (Complex.I * ((jetLabelSign α * inner ℝ z
          (⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ) : ℝ) : ℂ)) * φ.density z ∂φ.spectralMeasure) =
        (φ.jet m).latticeValue a := by
      rw [latticeValue, φ.jet_value_eq_integral_phase]
      apply integral_congr_ae
      filter_upwards [hone] with z hz
      dsimp only [f]
      rw [hz, one_mul, jetDerivativePolynomial_signed]
      ring
    rw [hv] at hh
    convert hh.tsum_eq using 1
    apply tsum_congr
    intro y
    congr 1
    simp [B, rgIntegerDisplacement]
  have hh := jetLatticeFourier_convolution φ.latticeValue B hφ
    (jetSmoothKernel_lattice_summable f hf hfz) q
  rw [jetSmoothKernel_latticeFourier f hf hfz q hq] at hh
  have hfun : (fun a => ∑' y : ℤ × ℤ, B (a - y) * φ.latticeValue y) =
      (φ.jet m).latticeValue := funext he
  rw [hfun] at hh
  rw [hh]
  calc
    _ = jetDerivativePolynomial m q * (χ q * jetLatticeFourier φ.latticeValue q) := by
      dsimp only [f]
      ring
    _ = _ := by
      rw [φ.smoothFilter_mul_latticeFourier_eq_self hRπ.le hφ χ hχ hχz hone q hq]

end TiltedIsing.Impl.RG
