-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedMarkIdentification
public import TiltedIsing.Impl.RG.ReferencePlanarWidthCoefficientTransfer

/-! # Adapted coefficients and periodized Gaussian coefficients

At fixed band and order the transported finite-volume coefficients converge in
total variation to the adapted selected planar coefficient. -/

public section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The finite-band selected coefficient is the total-variation limit of
the scaled coefficients for the actual periodized Gaussian. -/
theorem referencePlanar_p115_adaptedCoefficient_torus_tendsto
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0) :
    let w := s / Real.sqrt Δ
    let hw := div_pos hs (Real.sqrt_pos.2 hΔ)
    let a : ℂ := ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) ^ (2*r+q-1) *
      (((c false * c true)^r * ∏ i, c (χ i)) /
        (∏ i, if (α i).2 then c (α i).1 else 1))
    Tendsto (fun k =>
      (referencePlanar_adaptedCoefficient (r := r) s Δ h n χ α j D c -
        a • referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
          (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
          (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
            (div_pos (referencePlanar_side_pos k) hw) hw) χ α M h n j).variation univ)
      atTop (𝓝 0) := by
  dsimp only
  rw [referencePlanar_adaptedCoefficient_transport s Δ hs hΔ M h n hh hM χ α j D c hc]
  have H := referencePlanar_widthCoefficient_tendsto (r := r) (s / Real.sqrt Δ)
    (div_pos hs (Real.sqrt_pos.2 hΔ)) M h n hM χ α j
  have H' := ENNReal.Tendsto.const_mul (a := ‖((s^2 / |LinearMap.det
    D.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) ^ (2*r+q-1) *
      (((c false * c true)^r * ∏ i, c (χ i)) /
        (∏ i, if (α i).2 then c (α i).1 else 1))‖ₑ) H (Or.inr enorm_ne_top)
  simpa only [← smul_assoc, Complex.real_smul, Complex.ofReal_pow, ← smul_sub,
    VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul, enorm_eq_nnnorm, mul_zero] using H'

end TiltedIsing.Impl.RG
