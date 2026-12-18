-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationSymbolGevrey
import Mathlib.Tactic

/-! # A nonvacuous honeycomb shell dispersion

The equal-weight symbol `1 + exp(i k₁) + exp(i k₂)` realizes the
simple-zero dispersion assumptions of §5.4.1 [`sec:infrared-scales`]. Period indices
are integers throughout. This construction uses no constancy consequence
of the real-period predicate.
-/

@[expose] public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Equal positive liquid weights, normalized as in §5.1 [`sec:fat-determinant`]. -/
def honeycombUnitWeights : LiquidHoneycombWeights where
  a := 1
  b := 1
  c := 1
  a_pos := by norm_num
  b_pos := by norm_num
  c_pos := by norm_num
  a_lt := by norm_num
  b_lt := by norm_num
  c_lt := by norm_num
  max_eq_one := by norm_num

/-- The equal-weight honeycomb symbol on the universal momentum cover. -/
noncomputable def honeycombShellSymbol (k : ℝ × ℝ) : ℂ :=
  1 + Complex.exp (Complex.I * (k.1 : ℂ)) +
    Complex.exp (Complex.I * (k.2 : ℂ))

/-- The two specified honeycomb Fermi points (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def honeycombShellPoint (flavor : Fin 2) : ℝ × ℝ :=
  if flavor = 0 then (2 * Real.pi / 3, -(2 * Real.pi / 3))
  else (-(2 * Real.pi / 3), 2 * Real.pi / 3)

/-- The real differential `i(q₁ exp(i p₁) + q₂ exp(i p₂))`. -/
noncomputable def honeycombShellDifferentialAt (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℂ :=
  ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
    (Complex.I * Complex.exp (Complex.I * (p.1 : ℂ)))) +
  ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
    (Complex.I * Complex.exp (Complex.I * (p.2 : ℂ))))

/-- Integer translates by `2π` preserve the actual symbol. -/
theorem honeycombShellSymbol_periodic : IsMomentumPeriodic honeycombShellSymbol := by
  intro q m n
  have he (x : ℝ) (a : ℤ) :
      Complex.exp (Complex.I * ((x + 2 * Real.pi * (a : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x : ℂ)) := by
    have h := (Complex.exp_mul_I_periodic.int_mul a) (x : ℂ)
    convert h using 1 <;> push_cast <;> ring
  simp only [honeycombShellSymbol, Prod.fst_add, Prod.snd_add, he]

/-- The honeycomb symbol is globally Gevrey of order two. -/
theorem honeycombShellSymbol_gevreyTwo : IsGevreyTwo honeycombShellSymbol := by
  have he : kasteleynSymbol honeycombUnitWeights = honeycombShellSymbol := by
    funext k
    change (1 : ℂ) + 1 * _ + 1 * _ = _
    simp only [one_mul, honeycombShellSymbol]
  rw [← he]
  exact kasteleynSymbol_isGevreyTwo honeycombUnitWeights

/-- The differential is the derivative of the actual trigonometric symbol. -/
theorem honeycombShellSymbol_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt honeycombShellSymbol (honeycombShellDifferentialAt p) p := by
  let L₁ := Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  let L₂ := Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  convert ((L₁.hasFDerivAt.cexp).const_add 1).add (L₂.hasFDerivAt.cexp) using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro q
    simp [L₁, L₂, honeycombShellDifferentialAt, mul_comm, mul_left_comm]

private theorem honeycomb_exp (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [mul_comm]
  exact Complex.exp_ofReal_mul_I t

private theorem honeycomb_cos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

private theorem honeycomb_sin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

/-- The specified points are genuine zeros. -/
theorem honeycombShellSymbol_zero (flavor : Fin 2) :
    honeycombShellSymbol (honeycombShellPoint flavor) = 0 := by
  fin_cases flavor <;>
    dsimp only [honeycombShellSymbol, honeycombShellPoint] <;>
    rw [honeycomb_exp, honeycomb_exp] <;>
    apply Complex.ext <;>
    norm_num [Real.cos_neg, Real.sin_neg, honeycomb_cos, honeycomb_sin]

/-- The real and imaginary components of the differential at either zero. -/
theorem honeycombShellDifferential_components (flavor : Fin 2) (q : ℝ × ℝ) :
    (honeycombShellDifferentialAt (honeycombShellPoint flavor) q).re =
      (if flavor = 0 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)) * (q.2 - q.1) ∧
    (honeycombShellDifferentialAt (honeycombShellPoint flavor) q).im =
      -(q.1 + q.2) / 2 := by
  fin_cases flavor <;>
    dsimp only [honeycombShellPoint, honeycombShellDifferentialAt] <;>
    simp only [honeycomb_exp] <;>
    simp [Complex.mul_re, Complex.mul_im, Real.cos_neg, Real.sin_neg,
      honeycomb_cos, honeycomb_sin] <;> constructor <;> ring

/-- Each zero has a bijective real differential. -/
theorem honeycombShellDifferential_bijective (flavor : Fin 2) :
    Function.Bijective (honeycombShellDifferentialAt (honeycombShellPoint flavor)) := by
  let a := if flavor = 0 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)
  have ha : a ≠ 0 := by
    dsimp [a]
    split_ifs
    · positivity
    · exact neg_ne_zero.mpr (by positivity)
  constructor
  · intro x y h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    rw [(honeycombShellDifferential_components flavor x).1,
      (honeycombShellDifferential_components flavor y).1] at hr
    rw [(honeycombShellDifferential_components flavor x).2,
      (honeycombShellDifferential_components flavor y).2] at hi
    change a * (x.2 - x.1) = a * (y.2 - y.1) at hr
    have hd := mul_left_cancel₀ ha hr
    apply Prod.ext <;> linarith
  · intro z
    refine ⟨(-z.im - z.re / (2*a), -z.im + z.re / (2*a)), ?_⟩
    apply Complex.ext
    · rw [(honeycombShellDifferential_components flavor _).1]
      change a * ((-z.im + z.re / (2*a)) - (-z.im - z.re / (2*a))) = z.re
      field_simp
      <;> ring
    · rw [(honeycombShellDifferential_components flavor _).2]
      dsimp
      ring

/-- A compiled witness for the corrected integer-period dispersion carrier. -/
noncomputable def honeycombShellDispersionData : ShellDispersionData where
  D := honeycombShellSymbol
  p := honeycombShellPoint
  differential := fun flavor => honeycombShellDifferentialAt (honeycombShellPoint flavor)
  D_periodic := honeycombShellSymbol_periodic
  D_gevreyTwo := honeycombShellSymbol_gevreyTwo
  p_ne := by
    intro h
    have := congrArg Prod.fst h
    simp [honeycombShellPoint] at this
    linarith [Real.pi_pos]
  zero := honeycombShellSymbol_zero
  hasDifferential := fun _ => honeycombShellSymbol_hasFDerivAt _
  differential_bijective := honeycombShellDifferential_bijective

/-- The two honeycomb zeros stay a positive distance apart on the momentum torus. -/
theorem honeycombShellPoint_torus_separation :
    2 * Real.pi / 3 ≤ momentumTorusDistance
      (honeycombShellPoint 0) (honeycombShellPoint 1) := by
  apply le_csInf
  · exact ⟨momentumNorm (4 * Real.pi / 3, -(4 * Real.pi / 3)),
      0, 0, by simp [honeycombShellPoint]; congr 1 <;> ring⟩
  · rintro r ⟨m, n, rfl⟩
    have hx : 2 * Real.pi / 3 ≤ |4 * Real.pi / 3 - 2 * Real.pi * (m : ℝ)| := by
      rcases le_or_gt m 0 with hm | hm
      · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
        rw [abs_of_nonneg (by nlinarith [Real.pi_pos])]
        nlinarith [Real.pi_pos]
      · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
        rw [abs_of_nonpos (by nlinarith [Real.pi_pos])]
        nlinarith [Real.pi_pos]
    have hn (a b : ℝ) : |a| ≤ momentumNorm (a,b) := by
      unfold momentumNorm
      exact (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by nlinarith [sq_abs a])
    convert hx.trans (hn (4 * Real.pi / 3 - 2 * Real.pi * m)
      (-(4 * Real.pi / 3) - 2 * Real.pi * n)) using 1 <;>
      simp [honeycombShellPoint] <;> congr 1 <;> ring

/-- A strictly positive chart scale chosen from the canonical local-radius specs. -/
noncomputable def honeycombShellScale : ℝ :=
  min (Real.pi / 100)
    (min (shellLocalRadius honeycombShellDispersionData 0 / 8)
      (shellLocalRadius honeycombShellDispersionData 1 / 8))

/-- The chosen scale obeys all three geometric restrictions for infrared shells. -/
theorem honeycombShellScale_spec :
    0 < honeycombShellScale ∧ 4 * honeycombShellScale < Real.pi ∧
    (∀ flavor, 4 * honeycombShellScale < shellLocalRadius honeycombShellDispersionData flavor) ∧
    8 * honeycombShellScale < momentumTorusDistance
      (honeycombShellPoint 0) (honeycombShellPoint 1) := by
  have h₀ := shellLocalRadius_pos honeycombShellDispersionData 0
  have h₁ := shellLocalRadius_pos honeycombShellDispersionData 1
  have hp := Real.pi_pos
  have hpos : 0 < honeycombShellScale := by
    unfold honeycombShellScale
    positivity
  have hpbound : honeycombShellScale ≤ Real.pi / 100 := min_le_left _ _
  have h₀bound : honeycombShellScale ≤ shellLocalRadius honeycombShellDispersionData 0 / 8 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h₁bound : honeycombShellScale ≤ shellLocalRadius honeycombShellDispersionData 1 / 8 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hpos, by linarith, ?_, ?_⟩
  · intro flavor
    fin_cases flavor <;> dsimp <;> linarith
  · have := honeycombShellPoint_torus_separation
    linarith

end TiltedIsing.Impl.RG
