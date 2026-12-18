-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowForm
public import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Tactic

/-! # The spectral multiplier of an actual low-family jet

 The derivative labels in the position form
are the same Fourier multipliers used in the symbol. This calculation
retains the underlying spectral measure, including atomic measures.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Iterated differentiation does not change the positive measure
used to represent the finite complex spectral measure. -/
theorem JetLowFunction.iteratedDirectional_spectralMeasure {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (us : List ℂ) :
    (φ.iteratedDirectional us).spectralMeasure = φ.spectralMeasure := by
  induction us generalizing φ with
  | nil => rfl
  | cons u us ih => exact ih (φ.directional u)

/-- Iterated derivatives multiply the original density by the product
of their actual directional Fourier multipliers. -/
theorem JetLowFunction.iteratedDirectional_density {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (us : List ℂ) (q : ℂ) :
    (φ.iteratedDirectional us).density q =
      (us.map (fun u => jetDirectionalMultiplier α u q)).prod * φ.density q := by
  induction us generalizing φ with
  | nil => simp [JetLowFunction.iteratedDirectional]
  | cons u us ih =>
    rw [JetLowFunction.iteratedDirectional, ih]
    simp only [JetLowFunction.directional, List.map_cons, List.prod_cons]
    ring

/-- The real and imaginary unit directions are the two coordinate
directions used by jet multi-indices. -/
theorem jetDirectionalMultiplier_coordinate (α : Fin 4) (q : ℂ) (a : Fin 2) :
    jetDirectionalMultiplier α (if a = 0 then 1 else Complex.I) q =
      Complex.I * ((jetLabelSign α * jetMomentumCoordinate (q.re, q.im) a : ℝ) : ℂ) := by
  fin_cases a <;>
    simp [jetDirectionalMultiplier, jetMomentumCoordinate, real_inner_eq_re_inner ℂ]

/-- Coordinate jets keep exactly the original spectral measure. -/
theorem JetLowFunction.jet_spectralMeasure {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (m : JetMultiIndex) :
    (φ.jet m).spectralMeasure = φ.spectralMeasure :=
  φ.iteratedDirectional_spectralMeasure _

/-- The actual coordinate-jet density has the very multiplier used
in JetKernel.symbol, with the white-leg Fourier sign unchanged. -/
theorem JetLowFunction.jet_density {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (m : JetMultiIndex) (q : ℂ) :
    (φ.jet m).density q = jetLegMultiplier α m (q.re, q.im) * φ.density q := by
  rw [JetLowFunction.jet, φ.iteratedDirectional_density]
  have h0 := jetDirectionalMultiplier_coordinate α q 0
  have h1 := jetDirectionalMultiplier_coordinate α q 1
  simp only [Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false] at h0 h1
  simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    h0, h1, jetLegMultiplier, Fin.prod_univ_two]

/-- Each position-space jet is the integral of the original density
times its signed polynomial multiplier and Fourier phase. -/
theorem JetLowFunction.jet_value_eq_integral_phase {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (m : JetMultiIndex) (x : ℂ) :
    (φ.jet m).value x = ∫ q, Complex.exp (Complex.I *
      ((jetLabelSign α * inner ℝ q x : ℝ) : ℂ)) *
        (jetLegMultiplier α m (q.re, q.im) * φ.density q) ∂φ.spectralMeasure := by
  rw [(φ.jet m).value_eq_integral_phase, φ.jet_spectralMeasure]
  simp only [φ.jet_density]

end TiltedIsing.Impl.RG
