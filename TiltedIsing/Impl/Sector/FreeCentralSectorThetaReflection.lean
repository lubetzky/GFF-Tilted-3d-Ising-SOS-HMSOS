-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorThetaPhases

/-! # Theta correction under reversal of a period generator -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Complex
open scoped ComplexConjugate

noncomputable section

private theorem eta_reflect (τ : ℂ) : conj (ModularForm.eta τ) = ModularForm.eta (-conj τ) := by
  have hclosed : Topology.IsClosedEmbedding (conj : ℂ → ℂ) :=
    Complex.conjCLE.toHomeomorph.isClosedEmbedding
  unfold ModularForm.eta
  rw [map_mul, Topology.IsClosedEmbedding.map_tprod _ hclosed]
  congr 1
  · unfold Function.Periodic.qParam
    rw [← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    ring
  · refine tprod_congr fun n => ?_
    simp only [ModularForm.eta_q_eq_cexp, map_sub, map_one, ← Complex.exp_conj, map_mul,
      map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_add, map_natCast]
    congr 2
    ring

private theorem thetaRealPhase_reflect (a b : ℝ) (τ : ℂ) :
    freeSectorThetaRealPhase (-a) b (-conj τ) = freeSectorThetaRealPhase a b τ := by
  have hz : ((-a : ℝ) : ℂ) * (-conj τ) - (b : ℂ) = conj ((a : ℂ) * τ - (b : ℂ)) := by
    simp
  have he : (Real.pi : ℂ) * Complex.I * (-conj τ) * ((-a : ℝ) : ℂ) ^ 2 =
      conj ((Real.pi : ℂ) * Complex.I * τ * (a : ℂ) ^ 2) := by
    simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, neg_sq]
    ring
  unfold freeSectorThetaRealPhase
  rw [hz, ← jacobiTheta₂_conj, he, Complex.exp_conj, ← eta_reflect, ← map_mul, ← map_div₀]
  exact Complex.norm_conj _

private theorem exp_theta_arg (w : Circle) :
    Circle.exp (2 * Real.pi * freeSectorThetaArgument w) = -w := by
  rw [show 2 * Real.pi * freeSectorThetaArgument w = Complex.arg ((-w : Circle) : ℂ) by
    rw [freeSectorThetaArgument, Circle.coe_neg]
    field_simp [Real.pi_ne_zero]]
  exact Circle.exp_arg (-w)

/-- Statement — period-order dictionary for the proof of Lemma 5.41 [`lem:free-central-sector`].
Reversing the first period generator inverts its relative character
and sends the conformal shape to minus its complex conjugate. The
single-node correction is unchanged, including its branch endpoints. -/
theorem freeSectorThetaCorrection_reflect_fst (z : Circle × Circle) (τ : ℂ) :
    freeSectorThetaCorrection (z.1⁻¹, z.2) (-conj τ) =
      freeSectorThetaCorrection z τ := by
  let a := freeSectorThetaArgument z.1
  let b := freeSectorThetaArgument z.2
  have ha : Circle.exp (2 * Real.pi * -a) = -(z.1⁻¹) := by
    rw [mul_neg, Circle.exp_neg, exp_theta_arg, inv_neg]
  have hb : Circle.exp (2 * Real.pi * b) = -z.2 := exp_theta_arg z.2
  rw [freeSectorThetaCorrection_eq_realPhase (z.1⁻¹, z.2) (-conj τ) (-a) b ha hb,
    thetaRealPhase_reflect]
  rfl

end

end TiltedIsing.Impl.RG

end
