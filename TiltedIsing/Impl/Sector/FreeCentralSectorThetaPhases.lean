-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorThetaComparison

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Changing representatives of the theta phases -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Complex

noncomputable section

/-- The theta correction evaluated on real representatives of the two
half-character phases. The corresponding characters are
`(-exp(2πiφ), -exp(2πiψ))`. -/
def freeSectorThetaRealPhase (φ ψ : ℝ) (τ : ℂ) : ℝ :=
  ‖jacobiTheta₂ ((φ : ℂ) * τ - (ψ : ℂ)) τ *
    Complex.exp (Real.pi * Complex.I * τ * (φ : ℂ) ^ 2) / ModularForm.eta τ‖

private theorem periodic_thetaRealPhase_fst (ψ : ℝ) (τ : ℂ) :
    Function.Periodic (fun φ => freeSectorThetaRealPhase φ ψ τ) 1 := by
  intro φ
  change freeSectorThetaRealPhase (φ + 1) ψ τ = freeSectorThetaRealPhase φ ψ τ
  let z := (φ : ℂ) * τ - (ψ : ℂ)
  have hz : ((φ + 1 : ℝ) : ℂ) * τ - (ψ : ℂ) = z + τ := by
    dsimp [z]
    push_cast
    ring
  have he : -Real.pi * Complex.I * (τ + 2 * z) +
      Real.pi * Complex.I * τ * ((φ + 1 : ℝ) : ℂ) ^ 2 =
      Real.pi * Complex.I * τ * (φ : ℂ) ^ 2 + ((2 * Real.pi * ψ : ℝ) : ℂ) * Complex.I := by
    dsimp [z]
    push_cast
    ring
  unfold freeSectorThetaRealPhase
  rw [hz, jacobiTheta₂_add_left']
  change ‖(Complex.exp (-Real.pi * Complex.I * (τ + 2 * z)) * jacobiTheta₂ z τ) *
      Complex.exp (Real.pi * Complex.I * τ * ((φ + 1 : ℝ) : ℂ) ^ 2) / ModularForm.eta τ‖ =
    ‖jacobiTheta₂ z τ * Complex.exp (Real.pi * Complex.I * τ * (φ : ℂ) ^ 2) / ModularForm.eta τ‖
  rw [mul_comm (Complex.exp _) (jacobiTheta₂ z τ), mul_assoc, ← Complex.exp_add, he,
    Complex.exp_add]
  simp only [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem periodic_thetaRealPhase_snd (φ : ℝ) (τ : ℂ) :
    Function.Periodic (fun ψ => freeSectorThetaRealPhase φ ψ τ) 1 := by
  intro ψ
  change freeSectorThetaRealPhase φ (ψ + 1) τ = freeSectorThetaRealPhase φ ψ τ
  have hz : (φ : ℂ) * τ - ((ψ + 1 : ℝ) : ℂ) = (φ : ℂ) * τ - (ψ : ℂ) - 1 := by
    push_cast
    ring
  have he := jacobiTheta₂_add_left ((φ : ℂ) * τ - (ψ : ℂ) - 1) τ
  rw [sub_add_cancel] at he
  unfold freeSectorThetaRealPhase
  rw [hz, ← he]

private theorem thetaRealPhase_neg (φ ψ : ℝ) (τ : ℂ) :
    freeSectorThetaRealPhase (-φ) (-ψ) τ = freeSectorThetaRealPhase φ ψ τ := by
  unfold freeSectorThetaRealPhase
  push_cast
  rw [show -(φ : ℂ) * τ - -(ψ : ℂ) = -((φ : ℂ) * τ - (ψ : ℂ)) by ring,
    jacobiTheta₂_neg_left, neg_sq]

private theorem exp_thetaArgument (z : Circle) :
    Circle.exp (2 * Real.pi * freeSectorThetaArgument z) = -z := by
  rw [show 2 * Real.pi * freeSectorThetaArgument z = Complex.arg ((-z : Circle) : ℂ) by
    rw [freeSectorThetaArgument, Circle.coe_neg]
    field_simp [Real.pi_ne_zero]]
  exact Circle.exp_arg (-z)

/-- The principal-argument correction equals its evaluation on every
real lift of the phases. -/
theorem freeSectorThetaCorrection_eq_realPhase (z : Circle × Circle) (τ : ℂ)
    (φ ψ : ℝ) (hφ : Circle.exp (2 * Real.pi * φ) = -z.1)
    (hψ : Circle.exp (2 * Real.pi * ψ) = -z.2) :
    freeSectorThetaCorrection z τ = freeSectorThetaRealPhase φ ψ τ := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp ((exp_thetaArgument z.1).trans hφ.symm)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp ((exp_thetaArgument z.2).trans hψ.symm)
  have hn' : freeSectorThetaArgument z.1 = φ + (n : ℝ) := by
    apply (mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0))
    linear_combination hn
  have hm' : freeSectorThetaArgument z.2 = ψ + (m : ℝ) := by
    apply (mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0))
    linear_combination hm
  change freeSectorThetaRealPhase (freeSectorThetaArgument z.1)
    (freeSectorThetaArgument z.2) τ = _
  rw [hn', hm']
  have h₁ := ((periodic_thetaRealPhase_fst (ψ + (m : ℝ)) τ).zsmul n) φ
  have h₂ := ((periodic_thetaRealPhase_snd φ τ).zsmul m) ψ
  exact (by simpa only [zsmul_one] using h₁ : _ = freeSectorThetaRealPhase φ (ψ + ↑m) τ).trans
    (by simpa only [zsmul_one] using h₂)

/-- Inverting both unit-circle characters preserves the single-node
theta correction, including principal-argument branch endpoints. -/
theorem freeSectorThetaCorrection_inv (z : Circle × Circle) (τ : ℂ) :
    freeSectorThetaCorrection z⁻¹ τ = freeSectorThetaCorrection z τ := by
  let a := freeSectorThetaArgument z.1
  let b := freeSectorThetaArgument z.2
  have hinv (w : Circle) :
      Circle.exp (2 * Real.pi * -freeSectorThetaArgument w) = -(w⁻¹) := by
    rw [mul_neg, Circle.exp_neg, exp_thetaArgument, inv_neg]
  rw [freeSectorThetaCorrection_eq_realPhase z⁻¹ τ (-a) (-b) (hinv z.1) (hinv z.2),
    thetaRealPhase_neg]
  rfl

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. At a self-inverse parity twist,
the conjugate nodes contribute the square of one theta correction. -/
theorem freeSectorThetaProduct_eq_sq_of_selfInv (T : RGTorusShape)
    (ρ : OpenDensitySimplex) (θ : Circle × Circle) (hθ : θ⁻¹ = θ) :
    freeSectorThetaProduct T ρ θ =
      freeSectorThetaCorrection (θ / freeSectorMomentumCharacter T (freeFermiMomentum ρ))
        (freeSectorConformalShape T ρ) ^ 2 := by
  have h (k : ℝ × ℝ) : freeSectorMomentumCharacter T (-k) =
      (freeSectorMomentumCharacter T k)⁻¹ := by
    apply Prod.ext
    · change Circle.exp (_ * (-k.1) - _ * (-k.2)) = (Circle.exp (_ * k.1 - _ * k.2))⁻¹
      rw [← Circle.exp_neg]
      congr 1
      ring
    · change Circle.exp (_ * (-k.1) - _ * (-k.2)) = (Circle.exp (_ * k.1 - _ * k.2))⁻¹
      rw [← Circle.exp_neg]
      congr 1
      ring
  let ζ := freeSectorMomentumCharacter T (freeFermiMomentum ρ)
  let τ := freeSectorConformalShape T ρ
  have hratio : θ / ζ⁻¹ = (θ / ζ)⁻¹ := by
    calc
      _ = θ⁻¹ / ζ⁻¹ := by rw [hθ]
      _ = _ := by simp [div_eq_mul_inv, mul_comm]
  change freeSectorThetaCorrection (θ / ζ) τ *
    freeSectorThetaCorrection (θ / freeSectorMomentumCharacter T (-freeFermiMomentum ρ)) τ =
      freeSectorThetaCorrection (θ / ζ) τ ^ 2
  rw [h, show freeSectorMomentumCharacter T (freeFermiMomentum ρ) = ζ from rfl,
    hratio, freeSectorThetaCorrection_inv, pow_two]

end

end TiltedIsing.Impl.RG

end
