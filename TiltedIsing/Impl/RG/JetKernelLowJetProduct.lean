-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowJetSpectrum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Joint spectral representation of actual low-family jets

 This is the finite-product Fubini step;
neither absolute continuity nor a smooth density is required.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A product of actual low-family jets is the integral against the
product of their original spectral measures. The derivative factors
are precisely the factors of the jet-kernel symbol. -/
theorem JetLowFamily.jetValue_prod_eq_integral {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R n) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (∏ i, φ.jetValue i (a i) (x i)) =
      ∫ q : Fin n → ℂ, (∏ i,
        Complex.exp (Complex.I *
          ((jetLabelSign (a i).1 * inner ℝ (q i)
            (⟨((x i).1 : ℝ), ((x i).2 : ℝ)⟩ : ℂ) : ℝ) : ℂ)) *
          (jetLegMultiplier (a i).1 (a i).2 ((q i).re, (q i).im) *
            (φ i (a i).1).density (q i)))
        ∂Measure.pi (fun i => (φ i (a i).1).spectralMeasure) := by
  letI : ∀ i, IsFiniteMeasure (φ i (a i).1).spectralMeasure := fun i =>
    (φ i (a i).1).finite
  let F := fun (i : Fin n) (q : ℂ) =>
    Complex.exp (Complex.I *
      ((jetLabelSign (a i).1 * inner ℝ q
        (⟨((x i).1 : ℝ), ((x i).2 : ℝ)⟩ : ℂ) : ℝ) : ℂ)) *
      (jetLegMultiplier (a i).1 (a i).2 (q.re, q.im) * (φ i (a i).1).density q)
  calc
    _ = ∏ i, ∫ q, F i q ∂(φ i (a i).1).spectralMeasure := by
      apply Finset.prod_congr rfl
      intro i _
      exact (φ i (a i).1).jet_value_eq_integral_phase (a i).2 _
    _ = _ := (integral_fintype_prod_eq_prod
      (μ := fun i => (φ i (a i).1).spectralMeasure) F).symm

end TiltedIsing.Impl.RG
