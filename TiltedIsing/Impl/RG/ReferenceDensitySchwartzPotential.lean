-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensitySchwartzSamples
public import TiltedIsing.Impl.RG.ReferenceDensityTorusFourierIntegration
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Tactic

/-! # The periodized Schwartz potential and its torus multiplier -/

public section

open Filter MeasureTheory Set
open scoped FourierTransform BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- Schwartz decay gives an absolutely summable Fourier multiplier
on every one of the fixed-volume periodic lattices. -/
theorem referenceDensitySourceFourierSample_norm_summable
    (L : ℝ) (hL : 0 < L) (v : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    Summable (fun p => ‖referenceDensitySourceFourierSample L v p‖) := by
  let c : SchwartzMap ReferenceDensityGreenPlane ℂ := 𝓕 v
  let q := fun p : ℤ × ℤ => (finTwoArrowEquiv ℤ).symm p
  let A := SchwartzMap.seminorm ℝ 3 0 c
  have hs0 := EisensteinSeries.summable_one_div_norm_rpow (k := (3 : ℝ)) (by norm_num)
  have hs := ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr hs0).mul_left (A * L^3)
  apply hs.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ × ℤ)] with p hp
  let x : ReferenceDensityGreenPlane := WithLp.toLp 2 ![(p.1 : ℝ)/L, (p.2 : ℝ)/L]
  have hn : 0 < ‖q p‖ := norm_pos_iff.mpr (fun h => hp ((finTwoArrowEquiv ℤ).symm.injective
    (by simpa [q] using h)))
  have h₀ : |(p.1 : ℝ)| / L ≤ ‖x‖ := by
    rw [← abs_of_pos hL, ← abs_div]
    exact PiLp.norm_apply_le x (0 : Fin 2)
  have h₁ : |(p.2 : ℝ)| / L ≤ ‖x‖ := by
    rw [← abs_of_pos hL, ← abs_div]
    exact PiLp.norm_apply_le x (1 : Fin 2)
  have hxl : ‖q p‖ / L ≤ ‖x‖ := by
    dsimp only [q]
    rw [EisensteinSeries.norm_eq_max_natAbs]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    exact (div_le_iff₀ hL).2 (max_le ((div_le_iff₀ hL).1 h₀) ((div_le_iff₀ hL).1 h₁))
  have hc : ‖x‖^3 * ‖c x‖ ≤ A := SchwartzMap.norm_pow_mul_le_seminorm ℝ c 3 x
  have hle : (‖q p‖ / L)^3 * ‖c x‖ ≤ A :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxl 3) (norm_nonneg _)).trans hc
  have hsample : referenceDensitySourceFourierSample L v p = c x := rfl
  rw [hsample, Real.norm_of_nonneg (norm_nonneg _)]
  change ‖c x‖ ≤ (A * L^3) * ‖q p‖ ^ (-(3 : ℝ))
  rw [Real.rpow_neg (norm_nonneg _)]
  norm_num only [Real.rpow_ofNat]
  have hpos : 0 < (‖q p‖ / L)^3 := pow_pos (div_pos hn hL) 3
  have he : (A * L^3) * (‖q p‖^3)⁻¹ = A / (‖q p‖ / L)^3 := by
    rw [div_pow]
    field_simp
  rw [he, le_div_iff₀ hpos, mul_comm]
  exact hle

/-- The periodized potential in its absolutely convergent Fourier
representation. The torus area is supplied once by Haar readout. -/
@[expose] noncomputable def referenceDensitySchwartzTorusPotential (L : ℝ)
    (v : SchwartzMap ReferenceDensityGreenPlane ℂ) (z : ReferenceUVSquareTorus L) : ℂ :=
  ((L : ℂ)^2)⁻¹ * ∑' p : ℤ × ℤ,
    referenceDensitySourceFourierSample L v p * referenceDensityTorusCharacter L (-p) z

private theorem torusCharacter_norm (L : ℝ) (p : ℤ × ℤ) (z : ReferenceUVSquareTorus L) :
    ‖referenceDensityTorusCharacter L p z‖ = 1 := by
  simp only [referenceDensityTorusCharacter, norm_mul, fourier_apply, Circle.norm_coe, mul_one]

/-- The potential has a continuous torus representative. -/
theorem referenceDensitySchwartzTorusPotential_continuous (L : ℝ) (hL : 0 < L)
    (v : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    Continuous (referenceDensitySchwartzTorusPotential L v) := by
  apply continuous_const.mul
  apply continuous_tsum (u := fun p => ‖referenceDensitySourceFourierSample L v p‖)
  · intro p
    exact continuous_const.mul (referenceDensityTorusCharacter_continuous L (-p))
  · exact referenceDensitySourceFourierSample_norm_summable L hL v
  · intro p z
    simp only [norm_mul, torusCharacter_norm, mul_one, le_refl]

private theorem sample_neg_of_even (L : ℝ) (v : SchwartzMap ReferenceDensityGreenPlane ℂ)
    (hv : ∀ x, v (-x) = v x) (p : ℤ × ℤ) :
    referenceDensitySourceFourierSample L v (-p) = referenceDensitySourceFourierSample L v p := by
  have hneg : (fun x : ReferenceDensityGreenPlane => v (-x)) = v := funext hv
  unfold referenceDensitySourceFourierSample
  have hgrid : (WithLp.toLp 2 ![((-p).1 : ℝ)/L, ((-p).2 : ℝ)/L] : ReferenceDensityGreenPlane) =
      -(WithLp.toLp 2 ![(p.1 : ℝ)/L, (p.2 : ℝ)/L] : ReferenceDensityGreenPlane) := by
    ext i
    fin_cases i <;> simp [neg_div]
  rw [hgrid, ← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg, hneg]

/-- Evenness survives periodization. -/
theorem referenceDensitySchwartzTorusPotential_even (L : ℝ)
    (v : SchwartzMap ReferenceDensityGreenPlane ℂ) (hv : ∀ x, v (-x) = v x)
    (z : ReferenceUVSquareTorus L) :
    referenceDensitySchwartzTorusPotential L v (-z) = referenceDensitySchwartzTorusPotential L v z := by
  unfold referenceDensitySchwartzTorusPotential
  apply congrArg (fun x : ℂ => ((L : ℂ)^2)⁻¹ * x)
  calc
    _ = ∑' p : ℤ × ℤ,
        referenceDensitySourceFourierSample L v (-p) *
          referenceDensityTorusCharacter L (-(-p)) z := by
      apply tsum_congr
      intro p
      rw [sample_neg_of_even L v hv p]
      simp only [referenceDensityTorusCharacter, Prod.fst_neg, Prod.snd_neg, fourier_apply,
        zsmul_neg, neg_zsmul]
    _ = _ := (Equiv.neg (ℤ × ℤ)).tsum_eq
      (fun p => referenceDensitySourceFourierSample L v p * referenceDensityTorusCharacter L (-p) z)

/-- The actual unnormalized Haar Fourier readout of the periodized
potential is its planar sample. -/
theorem referenceDensitySchwartzTorusPotential_integral_character
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : SchwartzMap ReferenceDensityGreenPlane ℂ)
    (p : ℤ × ℤ) :
    (∫ z, referenceDensitySchwartzTorusPotential L v z * referenceDensityTorusCharacter L p z) =
      referenceDensitySourceFourierSample L v p := by
  let G := ReferenceUVSquareTorus L
  let f (q : ℤ × ℤ) (z : G) :=
    referenceDensitySourceFourierSample L v q * referenceDensityTorusCharacter L (-q+p) z
  have hf (q : ℤ × ℤ) : Integrable (f q) volume := by
    apply Continuous.integrable_of_hasCompactSupport _
      (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (referenceDensityTorusCharacter_continuous L (-q+p))
  have hnorm (q : ℤ × ℤ) (z : G) : ‖f q z‖ = ‖referenceDensitySourceFourierSample L v q‖ := by
    simp only [f, norm_mul, torusCharacter_norm, mul_one]
  have hs : Summable (fun q => ∫ z : G, ‖f q z‖) := by
    simp_rw [hnorm, integral_const, smul_eq_mul]
    exact (referenceDensitySourceFourierSample_norm_summable L hL v).mul_left _
  have hpoint (z : G) : referenceDensitySchwartzTorusPotential L v z *
      referenceDensityTorusCharacter L p z = ((L : ℂ)^2)⁻¹ * ∑' q, f q z := by
    unfold referenceDensitySchwartzTorusPotential
    rw [mul_assoc, ← tsum_mul_right]
    apply congrArg (((L : ℂ)^2)⁻¹ * ·)
    apply tsum_congr
    intro q
    rw [mul_assoc, referenceDensityTorusCharacter_mul]
  rw [show (fun z : G => referenceDensitySchwartzTorusPotential L v z *
      referenceDensityTorusCharacter L p z) = fun z : G =>
        ((L : ℂ)^2)⁻¹ * ∑' q, f q z from funext hpoint]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hf hs]
  have hc (q : ℤ × ℤ) : (∫ z : G, f q z) =
      if q = p then referenceDensitySourceFourierSample L v q * (L : ℂ)^2 else 0 := by
    rw [show (fun z => f q z) = fun z : G =>
      referenceDensitySourceFourierSample L v q * referenceDensityTorusCharacter L (-q+p) z from rfl,
      integral_const_mul, referenceDensityTorusCharacter_integral]
    by_cases hq : q = p
    · simp [hq]
    · have hzero : -q + p ≠ 0 := fun h => hq (by simpa using (eq_neg_of_add_eq_zero_right h).symm)
      simp [hq, hzero]
  simp_rw [hc]
  rw [tsum_eq_single p fun q hq => ite_eq_right hq, ite_eq_left rfl]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

end TiltedIsing.Impl.RG
