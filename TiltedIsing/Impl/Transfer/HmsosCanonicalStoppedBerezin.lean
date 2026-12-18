-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Unnormalized comparison in the four retained Grassmann variables -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

private theorem exp_norm_le {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (x : A) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [NormedSpace.exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only []
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x)).trans ?_
  refine (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x).tsum_le_tsum (fun n => ?_)
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖x‖)
  rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

private theorem exp_sub_one_norm_le {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (x : A) :
    ‖NormedSpace.exp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := by
  let f (n : ℕ) := ((n.factorial : ℂ)⁻¹) • x ^ n
  let g (n : ℕ) := ((n.factorial : ℝ)⁻¹) • ‖x‖ ^ n
  have hf : Summable (fun n => ‖f n‖) := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x
  have hg : Summable g := NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖x‖
  have hs : NormedSpace.exp x - 1 = ∑' n, f (n + 1) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    change (∑' n, f n) - 1 = _
    rw [← hf.of_norm.sum_add_tsum_nat_add 1]
    simp [f]
  rw [hs, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  change _ ≤ ‖x‖ * ∑' n, g n
  rw [← tsum_mul_left]
  have hshift := (summable_nat_add_iff 1).mpr hf
  refine (norm_tsum_le_tsum_norm hshift).trans (hshift.tsum_le_tsum (fun n => ?_) (hg.mul_left _))
  simp only [f, g, norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul, pow_succ]
  have hfac : ((n + 1).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
    apply inv_anti₀ (by exact_mod_cast Nat.factorial_pos n)
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  calc
    _ ≤ ((n + 1).factorial : ℝ)⁻¹ * ‖x‖ ^ n * ‖x‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_pow_le x n) (norm_nonneg _))) (by positivity)
    _ ≤ (n.factorial : ℝ)⁻¹ * ‖x‖ ^ n * ‖x‖ := by gcongr
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- The last-mode estimate in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. The coefficient bounds
are in the existing finite Grassmann algebra norm. The factor `P`
is the scalar prefactor on both sides of the retained-variable integral. -/
theorem hmsosStoppedBerezin_sub_le_of_remainders
    (P S ε : ℂ) (H R : Algebra 2) (hH : GrassmannEven H)
    {B U V E x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hB : ‖H‖ ≤ B) (hU : ‖S‖ ≤ U)
    (hV₀ : 0 ≤ V) (hV : ‖ε‖ ≤ V * x) (hE₀ : 0 ≤ E) (hE : ‖R‖ ≤ E * x) :
    ‖P * Complex.exp (S + ε) * berezin 2 (NormedSpace.exp (H + R)) -
        Complex.exp S * (P * berezin 2 (NormedSpace.exp H))‖ ≤
      ‖P‖ * (Real.exp (U + B + V + E) *
        ‖(berezin 2).toContinuousLinearMap‖ * (V + E)) * x := by
  let I : Algebra 2 →L[ℂ] ℂ := (berezin 2).toContinuousLinearMap
  let X := NormedSpace.exp H
  let Y := NormedSpace.exp R
  let Z := Complex.exp ε
  have hε : ‖ε‖ ≤ V := hV.trans (mul_le_of_le_one_right hV₀ hx₁)
  have hR : ‖R‖ ≤ E := hE.trans (mul_le_of_le_one_right hE₀ hx₁)
  have hX : ‖X‖ ≤ Real.exp B := (exp_norm_le H).trans (Real.exp_le_exp.mpr hB)
  have hY : ‖Y‖ ≤ Real.exp E := (exp_norm_le R).trans (Real.exp_le_exp.mpr hR)
  have hZ : ‖Z - 1‖ ≤ (V * x) * Real.exp V := by
    have h := exp_sub_one_norm_le ε
    rw [← Complex.exp_eq_exp_ℂ] at h
    exact h.trans (mul_le_mul hV (Real.exp_le_exp.mpr hε) (Real.exp_pos _).le
      (mul_nonneg hV₀ hx))
  have hY' : ‖Y - 1‖ ≤ (E * x) * Real.exp E :=
    (exp_sub_one_norm_le R).trans
      (mul_le_mul hE (Real.exp_le_exp.mpr hR) (Real.exp_pos _).le (mul_nonneg hE₀ hx))
  have hS : ‖Complex.exp S‖ ≤ Real.exp U :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hU)
  have hXY : ‖I (X * Y)‖ ≤ ‖I‖ * (Real.exp B * Real.exp E) :=
    (I.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul hX hY (norm_nonneg _) (Real.exp_pos _).le))
      (norm_nonneg _))
  have hXY' : ‖I (X * (Y - 1))‖ ≤ ‖I‖ * (Real.exp B * ((E * x) * Real.exp E)) :=
    (I.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans
        (mul_le_mul hX hY' (norm_nonneg _) (Real.exp_pos _).le)) (norm_nonneg _))
  let rationalNormedAlgebra : NormedAlgebra ℚ (Algebra 2) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [Complex.exp_add, NormedSpace.exp_add_of_commute (hH.commute R)]
  change ‖P * (Complex.exp S * Z) * I (X * Y) - Complex.exp S * (P * I X)‖ ≤ _
  have heq : P * (Complex.exp S * Z) * I (X * Y) - Complex.exp S * (P * I X) =
      P * Complex.exp S * ((Z - 1) * I (X * Y) + I (X * (Y - 1))) := by
    rw [mul_sub, mul_one, map_sub]
    ring
  rw [heq, norm_mul, norm_mul]
  have hinner : ‖(Z - 1) * I (X * Y) + I (X * (Y - 1))‖ ≤
      (V * x * Real.exp V) * (‖I‖ * (Real.exp B * Real.exp E)) +
        ‖I‖ * (Real.exp B * (E * x * Real.exp E)) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hXY')
    rw [norm_mul]
    exact mul_le_mul hZ hXY (norm_nonneg _) (by positivity)
  calc
    _ ≤ ‖P‖ * Real.exp U *
        ((V * x * Real.exp V) * (‖I‖ * (Real.exp B * Real.exp E)) +
          ‖I‖ * (Real.exp B * (E * x * Real.exp E))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hS (norm_nonneg _)) hinner
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]
      change _ ≤ ‖P‖ * (Real.exp U * Real.exp B * Real.exp V * Real.exp E *
        ‖I‖ * (V + E)) * x
      have h : ‖P‖ * Real.exp U *
          ((V * x * Real.exp V) * (‖I‖ * (Real.exp B * Real.exp E)) +
            ‖I‖ * (Real.exp B * (E * x * Real.exp E))) ≤
          ‖P‖ * (Real.exp U * Real.exp B * Real.exp V * Real.exp E *
            ‖I‖ * (V + E)) * x := by
        nlinarith only [mul_nonneg
          (by positivity : 0 ≤ ‖P‖ * Real.exp U * Real.exp B * Real.exp E * ‖I‖ * (E * x))
          (Real.one_le_exp hV₀ |> sub_nonneg.mpr)]
      exact h

end TiltedIsing.Impl.Transfer

end
