-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsCentralSector
import Mathlib.Tactic

/-! # The weight-ratio budget from the prescribed symbol value -/

public section

namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Transfer

private theorem fixedZeroPlusSine_pos (ρ : OpenDensitySimplex) :
    0 < Real.sin (coefficientRgOrientedFermiMomentum ρ).1 := by
  change 0 < Real.sin (Real.pi * (1 - ρ.val 0))
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos Real.pi_pos (sub_pos.mpr (openDensitySimplex_lt_one ρ 0))
  · calc
      Real.pi * (1 - ρ.val 0) < Real.pi * 1 :=
        mul_lt_mul_of_pos_left (by linarith [ρ.property.1 0]) Real.pi_pos
      _ = _ := mul_one _

private theorem fixedZeroPlusSine_continuous :
    Continuous (fun ρ : OpenDensitySimplex => Real.sin (coefficientRgOrientedFermiMomentum ρ).1) := by
  have h : Continuous (fun ρ : OpenDensitySimplex => ρ.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  exact Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub h))

private theorem fixedZeroWeight_c_uniform (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ m : ℝ, 0 < m ∧ ∀ w ∈ W.weights, m ≤ w.c := by
  let c (v : Fin 3 → ℝ) := v 2
  have hc : Continuous c := continuous_apply 2
  have hp : ∀ v ∈ coefficientRgLiquidWeightCoordinates '' W.weights, 0 < c v := by
    rintro _ ⟨w, _, rfl⟩
    exact w.c_pos
  obtain ⟨m, hm, h⟩ := W.coordinates_compact.exists_forall_le' hc.continuousOn hp
  exact ⟨m, hm, fun w hw => h _ ⟨w, hw, rfl⟩⟩

private theorem kasteleynSymbol_div_c (w : LiquidHoneycombWeights) (p : ℝ × ℝ) :
    kasteleynSymbol w p / (w.c : ℂ) =
      ((w.a / w.c : ℝ) : ℂ) + ((w.b / w.c : ℝ) : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ)) +
        Complex.exp (Complex.I * (p.2 : ℂ)) := by
  have hc : (w.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.c_pos.ne'
  simp only [kasteleynSymbol, Complex.ofReal_div]
  field_simp

private theorem fixedZeroWeightRatioDistance_le
    (ρ : OpenDensitySimplex) (w : LiquidHoneycombWeights) {m s : ℝ}
    (hm : 0 < m) (hc : m ≤ w.c) (hs : 0 < s)
    (hρ : s ≤ Real.sin (coefficientRgOrientedFermiMomentum ρ).1) :
    coefficientRgLiquidWeightRatioDistance w ρ ≤
      2 * (1 + 1 / s) / m * ‖kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ)‖ := by
  let p := coefficientRgOrientedFermiMomentum ρ
  let u := coefficientRgOrientedFreeWeights ρ
  let A := w.a / w.c - u.a / u.c
  let B := w.b / w.c - u.b / u.c
  let E := Complex.exp (Complex.I * (p.1 : ℂ))
  let z := kasteleynSymbol w p / (w.c : ℂ)
  have hbase : kasteleynSymbol u p = 0 := by
    have hp : liquidRootPlus u = p := (coefficientRgOrientedFreeWeights_roots ρ).1
    rw [← hp]
    exact kasteleynSymbol_liquidRootPlus_zero u
  have hdiff : (A : ℂ) + (B : ℂ) * E = z := by
    have hu := kasteleynSymbol_div_c u p
    rw [hbase, zero_div] at hu
    dsimp only [A, B, E, z]
    rw [kasteleynSymbol_div_c w p]
    simp only [Complex.ofReal_sub]
    linear_combination hu
  have hE : ‖E‖ = 1 := by simp [E, Complex.norm_exp, Complex.mul_re]
  have hEi : E.im = Real.sin p.1 := by
    change (Complex.exp (Complex.I * (p.1 : ℂ))).im = _
    rw [mul_comm, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
  have hzi : B * Real.sin p.1 = z.im := by
    have h := congrArg Complex.im hdiff
    simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, hEi] using h
  have hB : |B| ≤ ‖z‖ / s := by
    apply (le_div_iff₀ hs).mpr
    calc
      |B| * s ≤ |B| * Real.sin p.1 := mul_le_mul_of_nonneg_left hρ (abs_nonneg _)
      _ = |z.im| := by rw [← abs_of_pos (hs.trans_le hρ), ← abs_mul, hzi]
      _ ≤ ‖z‖ := Complex.abs_im_le_norm _
  have hA : |A| ≤ ‖z‖ + ‖z‖ / s := by
    have he : (A : ℂ) = z - (B : ℂ) * E := eq_sub_of_add_eq hdiff
    calc
      |A| = ‖(A : ℂ)‖ := (Complex.norm_real _).symm
      _ ≤ ‖z‖ + ‖((B : ℂ) * E)‖ := he ▸ norm_sub_le _ _
      _ ≤ ‖z‖ + ‖z‖ / s := by
        rw [norm_mul, hE, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add_right hB _
  let f (i : Fin 3) := coefficientRgLiquidEdgeWeight w i / coefficientRgLiquidEdgeWeight w 0 -
    freeWeights ρ i / freeWeights ρ 0
  have hfree (i : Fin 3) :
      coefficientRgLiquidEdgeWeight u i / coefficientRgLiquidEdgeWeight u 0 =
        freeWeights ρ i / freeWeights ρ 0 := by
    have h := PiLp.norm_apply_le (WithLp.toLp 2 (fun j : Fin 3 =>
      coefficientRgLiquidEdgeWeight u j / coefficientRgLiquidEdgeWeight u 0 -
        freeWeights ρ j / freeWeights ρ 0)) i
    change |coefficientRgLiquidEdgeWeight u i / coefficientRgLiquidEdgeWeight u 0 -
      freeWeights ρ i / freeWeights ρ 0| ≤ coefficientRgLiquidWeightRatioDistance u ρ at h
    rw [(coefficientRgOrientedFreeWeights_consistent ρ).1, abs_nonpos_iff] at h
    exact sub_eq_zero.mp h
  have hf₀ : f 0 = 0 := by
    dsimp only [f]
    rw [← hfree 0]
    change w.c / w.c - u.c / u.c = 0
    rw [div_self w.c_pos.ne', div_self u.c_pos.ne', sub_self]
  have hf₁ : f 1 = B := by simp only [f, ← hfree 1]; rfl
  have hf₂ : f 2 = A := by simp only [f, ← hfree 2]; rfl
  have hv : coefficientRgLiquidWeightRatioDistance w ρ ≤ 2 * (‖z‖ + ‖z‖ / s) := by
    change ‖WithLp.toLp 2 f‖ ≤ _
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (WithLp.toLp 2 f)
    change ‖WithLp.toLp 2 f‖ ^ 2 = ∑ i : Fin 3, ‖f i‖ ^ 2 at hsq
    rw [Fin.sum_univ_three, hf₀, hf₁, hf₂, norm_zero, zero_pow (by decide), zero_add] at hsq
    have hb' : |B| ≤ ‖z‖ + ‖z‖ / s := by linarith [norm_nonneg z]
    have ha' := pow_le_pow_left₀ (abs_nonneg A) hA 2
    have hb'' := pow_le_pow_left₀ (abs_nonneg B) hb' 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hsq
    have hn : 0 ≤ ‖z‖ + ‖z‖ / s := by positivity
    nlinarith [sq_nonneg (‖z‖ + ‖z‖ / s), norm_nonneg (WithLp.toLp 2 f)]
  have hz : ‖z‖ ≤ ‖kasteleynSymbol w p‖ / m := by
    rw [show ‖z‖ = ‖kasteleynSymbol w p‖ / w.c by
      rw [show z = _ from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w.c_pos]]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm hc
  calc
    coefficientRgLiquidWeightRatioDistance w ρ ≤ 2 * (‖z‖ + ‖z‖ / s) := hv
    _ ≤ 2 * (‖kasteleynSymbol w p‖ / m + (‖kasteleynSymbol w p‖ / m) / s) := by gcongr
    _ = 2 * (1 + 1 / s) / m * ‖kasteleynSymbol w p‖ := by ring

/-- One constant bounds the weight-ratio displacement by the absolute
bare symbol value at the prescribed zero, uniformly on compact sets of
densities and liquid weights. Substitution of `μ_ω(p)=s₀y₀` gives the
weight term of the tuning estimate (eq. (5.52) [`eq:fixed-zero-tuning`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgFixedZeroWeightRatioDistance_uniform
    (K : Set OpenDensitySimplex) (hK : IsCompact K) (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ K, ∀ w ∈ W.weights,
      coefficientRgLiquidWeightRatioDistance w ρ ≤
        C * ‖kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ)‖ := by
  obtain ⟨s, hs, hρ⟩ := hK.exists_forall_le' fixedZeroPlusSine_continuous.continuousOn
    (fun ρ _ => fixedZeroPlusSine_pos ρ)
  obtain ⟨m, hm, hw⟩ := fixedZeroWeight_c_uniform W
  exact ⟨2 * (1 + 1 / s) / m, by positivity, fun ρ hρK w hwW =>
    fixedZeroWeightRatioDistance_le ρ w hm (hw w hwW) hs (hρ ρ hρK)⟩

end TiltedIsing.Impl.RG
