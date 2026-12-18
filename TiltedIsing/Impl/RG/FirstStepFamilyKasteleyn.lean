-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsCore
public import TiltedIsing.Impl.RG.PhysicalDispersion
import Mathlib.Tactic

/-! # Original Kasteleyn dispersion bridge

The bare symbol in the proof of Lemma 5.27 [`lem:moving-first-integration`] is the frozen
Kasteleyn symbol, in the original momentum coordinates.
-/

@[expose] public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- The original trigonometric polynomial on the complex momentum plane. -/
noncomputable def kasteleynBareDispersion (w : LiquidHoneycombWeights) : BareDispersion where
  μ := fun z => kasteleynSymbol w (z.re, z.im)
  smooth := by
    have hr : ContDiff ℝ ∞ (Complex.ofRealCLM.comp Complex.reCLM) :=
      (Complex.ofRealCLM.comp Complex.reCLM).contDiff
    have hi : ContDiff ℝ ∞ (Complex.ofRealCLM.comp Complex.imCLM) :=
      (Complex.ofRealCLM.comp Complex.imCLM).contDiff
    exact (contDiff_const.add (contDiff_const.mul (contDiff_const.mul hr).cexp)).add
      (contDiff_const.mul (contDiff_const.mul hi).cexp)

/-- The real differential, expressed in complex momentum coordinates. -/
noncomputable def kasteleynBareDifferential (w : LiquidHoneycombWeights) (p : ℂ) :
    ℂ →L[ℝ] ℂ :=
  ((Complex.ofRealCLM.comp Complex.reCLM).smulRight
    ((w.b : ℂ) * Complex.I * Complex.exp (Complex.I * (p.re : ℂ)))) +
  ((Complex.ofRealCLM.comp Complex.imCLM).smulRight
    ((w.c : ℂ) * Complex.I * Complex.exp (Complex.I * (p.im : ℂ))))

/-- Derivative of the original symbol, without any dressed denominator. -/
theorem kasteleynBareDispersion_hasFDerivAt (w : LiquidHoneycombWeights) (p : ℂ) :
    HasFDerivAt (kasteleynBareDispersion w).μ (kasteleynBareDifferential w p) p := by
  have hr := (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt (x := p)
  have hi := (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt (x := p)
  have hb := ((hr.const_mul Complex.I).cexp).const_mul (w.b : ℂ)
  have hc := ((hi.const_mul Complex.I).cexp).const_mul (w.c : ℂ)
  convert (hasFDerivAt_const (w.a : ℂ) p).add hb |>.add hc using 1
  · rfl
  · ext z <;> simp [kasteleynBareDifferential] <;> ring

/-- Nonsingularity follows from the existing liquid-root Jacobian theorem. -/
theorem kasteleynBareDifferential_injective (w : LiquidHoneycombWeights) (p : ℂ)
    (hp : (p.re, p.im) = liquidRootPlus w ∨ (p.re, p.im) = liquidRootMinus w) :
    Function.Injective (kasteleynBareDifferential w p) := by
  have hd := (kasteleynJacobianDeterminant_nonzero_at_root w (p.re, p.im) hp).2
  intro x y hxy
  have hr := congrArg Complex.re hxy
  have hi := congrArg Complex.im hxy
  simp [kasteleynBareDifferential, Complex.exp_re, Complex.exp_im, Complex.mul_re,
    Complex.mul_im] at hr hi
  have hx : kasteleynJacobianDeterminant w (p.re, p.im) * (x.re-y.re) = 0 := by
    unfold kasteleynJacobianDeterminant
    linear_combination w.c * Real.cos p.im * hr + w.c * Real.sin p.im * hi
  have hy : kasteleynJacobianDeterminant w (p.re, p.im) * (x.im-y.im) = 0 := by
    unfold kasteleynJacobianDeterminant
    linear_combination -w.b * Real.cos p.re * hr - w.b * Real.sin p.re * hi
  exact Complex.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hd))

/-- Both liquid zeros are simple for the original bare dispersion (§5.1 [`sec:fat-determinant`]). -/
theorem kasteleynBareDispersion_simpleZero (w : LiquidHoneycombWeights) (p : ℂ)
    (hp : (p.re, p.im) = liquidRootPlus w ∨ (p.re, p.im) = liquidRootMinus w) :
    IsSimpleDispersionZero (kasteleynBareDispersion w) p where
  value_eq_zero := by
    change kasteleynSymbol w (p.re, p.im) = 0
    rcases hp with hp | hp
    · rw [hp]; exact kasteleynSymbol_liquidRootPlus_zero w
    · rw [hp]; exact kasteleynSymbol_liquidRootMinus_zero w
  differential := by
    let A := kasteleynBareDifferential w p
    have hinj : Function.Injective A := kasteleynBareDifferential_injective w p hp
    have hsurj : Function.Surjective A := LinearMap.surjective_of_injective hinj
    let E := ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
    exact ⟨E, kasteleynBareDispersion_hasFDerivAt w p⟩

/-- The whole-plane identification preserves the original operator. -/
theorem kasteleynBareDispersion_plane (w : LiquidHoneycombWeights) (k : ℝ × ℝ) :
    (kasteleynBareDispersion w).μ (physicalPlaneToComplex k) = kasteleynSymbol w k := by
  simp [kasteleynBareDispersion, physicalPlaneToComplex]

/-- The plus root in complex momentum coordinates is a simple zero. -/
theorem kasteleynBareDispersion_simpleZero_plus (w : LiquidHoneycombWeights) :
    IsSimpleDispersionZero (kasteleynBareDispersion w)
      (physicalPlaneToComplex (liquidRootPlus w)) := by
  apply kasteleynBareDispersion_simpleZero
  left
  simp [physicalPlaneToComplex]

/-- The minus root in complex momentum coordinates is a simple zero. -/
theorem kasteleynBareDispersion_simpleZero_minus (w : LiquidHoneycombWeights) :
    IsSimpleDispersionZero (kasteleynBareDispersion w)
      (physicalPlaneToComplex (liquidRootMinus w)) := by
  apply kasteleynBareDispersion_simpleZero
  right
  simp [physicalPlaneToComplex]

/-- Integer momentum periodicity of the frozen original operator. -/
theorem kasteleynBareDispersion_periodic (w : LiquidHoneycombWeights)
    (k : ℝ × ℝ) (m n : ℤ) :
    kasteleynSymbol w (k + (2*Real.pi*(m:ℝ), 2*Real.pi*(n:ℝ))) =
      kasteleynSymbol w k := by
  have he (x : ℝ) (a : ℤ) :
      Complex.exp (Complex.I * ((x + 2 * Real.pi * (a : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x : ℂ)) := by
    have h := (Complex.exp_mul_I_periodic.int_mul a) (x : ℂ)
    convert h using 1 <;> push_cast <;> ring
  simp only [kasteleynSymbol, Prod.fst_add, Prod.snd_add, he]

/-- Physical dispersion setup over the original Kasteleyn operator. The scale,
chart parameter and radial cutoff remain explicit source data (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def kasteleynPhysicalDispersionSetup (w : LiquidHoneycombWeights)
    (s0 : {s : ℝ // 0 < s}) (y : PhysicalChartParameter)
    (hy : y ∈ physicalParameterChartDomain (kasteleynBareDispersion w)
      (physicalPlaneToComplex (liquidRootPlus w))
      (kasteleynBareDispersion_simpleZero_plus w) s0)
    (chi : ℝ × ℝ → ℝ) (hG : IsGevreyTwo chi)
    (hE : ∀ q, chi (-q) = chi q)
    (hR : ∀ q r, momentumNorm q = momentumNorm r → chi q = chi r)
    (h1 : ∀ q, momentumNorm q ≤ 1 → chi q = 1)
    (h0 : ∀ q, 2 ≤ momentumNorm q → chi q = 0) : PhysicalDispersionSetup where
  D := kasteleynBareDispersion w
  p0 := physicalPlaneToComplex (liquidRootPlus w)
  hp0 := kasteleynBareDispersion_simpleZero_plus w
  s0 := s0
  y := y
  yInChart := hy
  chi := chi
  chiGevreyTwo := hG
  chiEven := hE
  chiRadial := hR
  chi_one := h1
  chi_zero := h0
  mu := kasteleynSymbol w
  mu_eq := fun k => (kasteleynBareDispersion_plane w k).symm
  mu_periodic := kasteleynBareDispersion_periodic w

end TiltedIsing.Impl.RG
