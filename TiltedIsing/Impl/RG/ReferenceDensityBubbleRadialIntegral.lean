-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityBubbleUV
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Radial evaluation of the ultraviolet bubble integral

The profile is radial by construction. This module records the directional derivative needed to
reduce its two-dimensional transition-annulus integral to a one-dimensional boundary term.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped Topology
open MeasureTheory Filter

/-- The radial factor after polar coordinates, with support exactly on the cutoff transition. -/
noncomputable def referenceDensityBubbleUVRadialFactor (c r : ℝ) : ℝ :=
  r * Real.smoothTransition ((4 - (c * r) ^ 2) / 3) *
    deriv Real.smoothTransition ((4 - (c * r) ^ 2) / 3)

/-- The angular chiral factor in the polar-coordinate bubble integrand. -/
noncomputable def referenceDensityBubbleUVAngularFactor
    (ω : Bool) (p : ℤ × ℤ) (θ : ℝ) : ℂ :=
  (((p.1 : ℂ) * (Real.cos θ : ℂ) + (p.2 : ℂ) * (Real.sin θ : ℂ)) *
    (Complex.I * (Real.cos θ : ℂ) +
      (((if ω then Real.sin θ else -Real.sin θ : ℝ) : ℂ))))

private theorem referenceDensityBubbleUVIntegral_box_eq_univ
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) :
    (∫ z in referenceDensityBubbleUVBox L,
        referenceDensityBubbleUVIntegrand L ω p z) =
      ∫ z, referenceDensityBubbleUVIntegrand L ω p z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  exact referenceDensityBubbleUVIntegrand_eq_zero_of_not_mem_box L hL ω p z hz

private theorem referenceDensityBubbleUVIntegral_eq_polar
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) :
    (∫ z : Fin 2 → ℝ, referenceDensityBubbleUVIntegrand L ω p z) =
      ∫ q in polarCoord.target, q.1 •
        referenceDensityBubbleUVIntegrand L ω p (MeasurableEquiv.finTwoArrow.symm
          (polarCoord.symm q)) := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  calc
    _ = ∫ q : ℝ × ℝ, referenceDensityBubbleUVIntegrand L ω p (e.symm q) := by
      trans ∫ z : Fin 2 → ℝ,
        referenceDensityBubbleUVIntegrand L ω p (e.symm (e z))
      · apply integral_congr_ae
        filter_upwards [] with z
        congr 1
        funext i
        fin_cases i <;> rfl
      have h := (volume_preserving_finTwoArrow ℝ).integral_comp'
        (fun q : ℝ × ℝ => referenceDensityBubbleUVIntegrand L ω p (e.symm q))
      simpa [e] using h
    _ = _ := (integral_comp_polarCoord_symm (fun q =>
      referenceDensityBubbleUVIntegrand L ω p (e.symm q))).symm

/-- Directional derivative of the concrete smooth radial cutoff. -/
theorem honeycombShellCutoff_fderiv_apply (q v : ℝ × ℝ) :
    (fderiv ℝ honeycombShellCutoff q) v =
      deriv Real.smoothTransition ((4 - (q.1 ^ 2 + q.2 ^ 2)) / 3) *
        (-(2 / 3 : ℝ) * (q.1 * v.1 + q.2 * v.2)) := by
  let g : ℝ × ℝ → ℝ := fun z => 4 / 3 + z.1 ^ 2 * (-1 / 3) + z.2 ^ 2 * (-1 / 3)
  have hcut : honeycombShellCutoff = Real.smoothTransition ∘ g := by
    funext z
    dsimp [g, honeycombShellCutoff]
    congr 1
    ring
  have harg : g q = (4 - (q.1 ^ 2 + q.2 ^ 2)) / 3 := by
    dsimp [g]
    ring
  have hg : DifferentiableAt ℝ g q := by
    dsimp [g]
    fun_prop
  have houter : DifferentiableAt ℝ Real.smoothTransition (g q) := by
    exact (Real.smoothTransition.contDiffAt (x := g q) (n := 1)).differentiableAt_one
  have hcomp : fderiv ℝ (Real.smoothTransition ∘ g) q =
      (fderiv ℝ Real.smoothTransition (g q)).comp (fderiv ℝ g q) :=
    fderiv_comp (f := g) (g := Real.smoothTransition) (x := q) houter hg
  rw [hcut, hcomp]
  rw [← toSpanSingleton_deriv]
  have hinner : (fderiv ℝ g q) v =
      (-(2 / 3 : ℝ) * (q.1 * v.1 + q.2 * v.2)) := by
    dsimp [g]
    have hfst : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.1) q := by fun_prop
    have hsnd : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.2) q := by fun_prop
    rw [fderiv_fun_add (by fun_prop) (by fun_prop), fderiv_const_add]
    rw [fderiv_mul_const (c := fun z : ℝ × ℝ => z.1 ^ 2)
          (hfst.pow 2) (-1 / 3),
        fderiv_mul_const (c := fun z : ℝ × ℝ => z.2 ^ 2)
          (hsnd.pow 2) (-1 / 3)]
    have hpowFst : fderiv ℝ (fun z : ℝ × ℝ => z.1 ^ 2) q =
        (2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      change fderiv ℝ ((fun z : ℝ × ℝ => z.1) ^ 2) q = _
      rw [fderiv_pow 2 hfst, fderiv_fst]
      simp
    have hpowSnd : fderiv ℝ (fun z : ℝ × ℝ => z.2 ^ 2) q =
        (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      change fderiv ℝ ((fun z : ℝ × ℝ => z.2) ^ 2) q = _
      rw [fderiv_pow 2 hsnd, fderiv_snd]
      simp
    rw [hpowFst, hpowSnd]
    simp [ContinuousLinearMap.smul_apply]
    ring
  rw [ContinuousLinearMap.comp_apply, hinner, harg]
  simp [ContinuousLinearMap.toSpanSingleton_apply]
  ring

/-- The smooth transition is locally flat to the left of its support. -/
theorem smoothTransition_deriv_eq_zero_of_lt_zero {u : ℝ} (hu : u < 0) :
    deriv Real.smoothTransition u = 0 := by
  have heq : Real.smoothTransition =ᶠ[𝓝 u] fun _ : ℝ => 0 := by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact Real.smoothTransition.zero_of_nonpos hx.le
  have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 u := hasDerivAt_const u 0
  simpa using (hconst.congr_of_eventuallyEq heq).deriv

/-- The smooth transition is locally flat to the right of its plateau. -/
theorem smoothTransition_deriv_eq_zero_of_one_lt {u : ℝ} (hu : 1 < u) :
    deriv Real.smoothTransition u = 0 := by
  have heq : Real.smoothTransition =ᶠ[𝓝 u] fun _ : ℝ => 1 := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact Real.smoothTransition.one_of_one_le hx.le
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 u := hasDerivAt_const u 1
  simpa using (hconst.congr_of_eventuallyEq heq).deriv

/-- The half-shifted-plane integrand in polar coordinates factors into its radial profile and
the chiral angular polynomial. -/
theorem referenceDensityBubbleUVIntegrand_polar_factor
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ)
    (r θ : ℝ) (hr : 0 < r) :
    let c := 2 * Real.pi / L
    r • referenceDensityBubbleUVIntegrand L ω p
      (![r * Real.cos θ, r * Real.sin θ] : Fin 2 → ℝ) =
      (((-(4 / 3 : ℝ) * c : ℝ) : ℂ) *
        (referenceDensityBubbleUVRadialFactor c r : ℂ) *
        referenceDensityBubbleUVAngularFactor ω p θ) := by
  dsimp only
  let c : ℝ := 2 * Real.pi / L
  have hc : 0 < c := by dsimp [c]; positivity
  let z : Fin 2 → ℝ := ![r * Real.cos θ, r * Real.sin θ]
  let q : ℝ × ℝ := (c * r * Real.cos θ, c * r * Real.sin θ)
  let v : ℝ × ℝ := referenceDensityPeriodicMomentum L p
  have hq : referenceDensityBubbleUVCoordinate L z = q := by
    ext <;> simp [z, q, referenceDensityBubbleUVCoordinate, c, Prod.smul_mk] <;> ring
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    simpa [add_comm] using Real.sin_sq_add_cos_sq θ
  have hsq : q.1 ^ 2 + q.2 ^ 2 = (c * r) ^ 2 := by
    dsimp [q]
    nlinarith [htrig]
  have hnorm : momentumNorm q = c * r := by
    rw [momentumNorm, hsq, Real.sqrt_sq_eq_abs, abs_of_pos (mul_pos hc hr)]
  have harg : (4 - (q.1 ^ 2 + q.2 ^ 2)) / 3 = (4 - (c * r) ^ 2) / 3 := by
    rw [hsq]
  have hcut : honeycombShellCutoff q =
      Real.smoothTransition ((4 - (c * r) ^ 2) / 3) := by
    simp [honeycombShellCutoff, harg]
  have hv : v.1 = c * p.1 ∧ v.2 = c * p.2 := by
    constructor <;> simp [v, referenceDensityPeriodicMomentum, c, Prod.smul_mk]
  have hdot : q.1 * v.1 + q.2 * v.2 =
      c ^ 2 * r * ((p.1 : ℝ) * Real.cos θ + (p.2 : ℝ) * Real.sin θ) := by
    rw [hv.1, hv.2]
    dsimp [q]
    push_cast
    ring
  have hdisp : referenceDensityDiracDispersion ω
      ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) =
      ((c * r : ℝ) : ℂ) * referenceDensityDiracDispersion ω
        ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) := by
    cases ω <;> simp [referenceDensityDiracDispersion, q] <;> push_cast <;> ring
  have hconj : star (referenceDensityDiracDispersion ω
      ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) =
      ((c * r : ℝ) : ℂ) * star (referenceDensityDiracDispersion ω
        ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) := by
    rw [hdisp]
    simp [Complex.star_def]
  have hcosStar : star (Real.cos θ : ℂ) = (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.star_def, ← Complex.cos_conj]
    simp
  have hsinStar : star (Real.sin θ : ℂ) = (Real.sin θ : ℂ) := by
    rw [Complex.ofReal_sin, Complex.star_def, ← Complex.sin_conj]
    simp
  have hcosComplexStar : star (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
    rw [← Complex.ofReal_cos]
    exact hcosStar
  have hsinComplexStar : star (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
    rw [← Complex.ofReal_sin]
    exact hsinStar
  have hunitStar : star (referenceDensityDiracDispersion ω
      ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) =
      Complex.I * (Real.cos θ : ℂ) +
        (((if ω then Real.sin θ else -Real.sin θ : ℝ) : ℂ)) := by
    cases ω <;>
      simp [referenceDensityDiracDispersion, Complex.ofReal_cos, Complex.ofReal_sin,
        hcosComplexStar, hsinComplexStar] <;> ring
  have hF : referenceDensityBubbleUVIntegrand L ω p z =
      (honeycombShellCutoff q : ℂ) *
        (2 * ((fderiv ℝ honeycombShellCutoff q) v : ℝ) : ℂ) *
        referenceDensityBubbleRegularizedInverse ω q := by
    simp [referenceDensityBubbleUVIntegrand, hq, v]
  have hAnnFactor : ∀ (ha : 1 ≤ c * r ∧ c * r ≤ 2),
      r • referenceDensityBubbleUVIntegrand L ω p z =
        (((-(4 / 3 : ℝ) * c : ℝ) : ℂ) *
          (referenceDensityBubbleUVRadialFactor c r : ℂ) *
          referenceDensityBubbleUVAngularFactor ω p θ) := by
    intro ha
    have hcr : 0 < c * r := mul_pos hc hr
    have hcr2 : (1 / 4 : ℝ) ≤ momentumNorm q ^ 2 := by
      rw [hnorm]
      have hcr1 : 1 ≤ c * r := ha.1
      nlinarith
    have hcrne : ((c * r : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr hcr.ne'
    have hreg : referenceDensityBubbleRegularizedInverse ω q =
        ((c * r : ℝ) : ℂ)⁻¹ *
          star (referenceDensityDiracDispersion ω
            ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) := by
      rw [referenceDensityBubbleRegularizedInverse,
        max_eq_left hcr2, hconj, hnorm]
      push_cast
      have hdenne : (c ^ 2 * r ^ 2 : ℝ) ≠ 0 := by positivity
      have hdenneC : ((c ^ 2 * r ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hdenne
      field_simp [hcrne, hdenneC]
    have hderiv : (fderiv ℝ honeycombShellCutoff q) v =
        deriv Real.smoothTransition ((4 - (c * r) ^ 2) / 3) *
          (-(2 / 3 : ℝ) * c ^ 2 * r *
            ((p.1 : ℝ) * Real.cos θ + (p.2 : ℝ) * Real.sin θ)) := by
      rw [honeycombShellCutoff_fderiv_apply, harg, hdot]
      ring
    rw [hF, hcut, hderiv, hreg, hunitStar]
    simp only [referenceDensityBubbleUVRadialFactor,
      referenceDensityBubbleUVAngularFactor]
    change (r : ℂ) * _ = _
    push_cast
    field_simp [hcrne]
    ring
  by_cases ha : 1 ≤ c * r ∧ c * r ≤ 2
  · exact hAnnFactor ha
  · have hlow : c * r < 1 ∨ 2 < c * r := by
      rcases lt_or_ge (c * r) 1 with hlo | hlo
      · exact Or.inl hlo
      · have hhi : ¬ c * r ≤ 2 := fun hh => ha ⟨hlo, hh⟩
        exact Or.inr (lt_of_not_ge hhi)
    rcases hlow with hlo | hhi
    · have hargone : 1 < (4 - (c * r) ^ 2) / 3 := by
        have hsqlt : (c * r) ^ 2 < 1 := by
          have hpos : 0 < (1 - c * r) * (1 + c * r) :=
            mul_pos (by linarith) (by positivity)
          nlinarith
        nlinarith
      have hzero := smoothTransition_deriv_eq_zero_of_one_lt hargone
      have hderiv : (fderiv ℝ honeycombShellCutoff q) v = 0 := by
        rw [honeycombShellCutoff_fderiv_apply, harg, hdot, hzero]
        ring
      have hrad0 : referenceDensityBubbleUVRadialFactor c r = 0 := by
        simp [referenceDensityBubbleUVRadialFactor, hzero]
      rw [hF, hcut, hderiv, hrad0]
      simp
    · have hargzero : (4 - (c * r) ^ 2) / 3 < 0 := by
        have hsqgt : 4 < (c * r) ^ 2 := by
          have hpos : 0 < (c * r - 2) * (c * r + 2) :=
            mul_pos (by linarith) (by linarith)
          nlinarith
        nlinarith
      have hzero := smoothTransition_deriv_eq_zero_of_lt_zero hargzero
      have hderiv : (fderiv ℝ honeycombShellCutoff q) v = 0 := by
        rw [honeycombShellCutoff_fderiv_apply, harg, hdot, hzero]
        ring
      have hrad0 : referenceDensityBubbleUVRadialFactor c r = 0 := by
        simp [referenceDensityBubbleUVRadialFactor, hzero]
      rw [hF, hcut, hderiv, hrad0]
      simp

private theorem referenceDensityBubbleUVIntervalIntegral_complex_ofReal
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, (f x : ℂ)) = (∫ x in a..b, f x : ℝ) := by
  rw [intervalIntegral.integral_of_le hab, integral_complex_ofReal,
    ← intervalIntegral.integral_of_le hab]

private theorem referenceDensityBubbleUVCosSq_intervalIntegral :
    (∫ θ in (-Real.pi)..Real.pi, (Real.cos θ : ℂ) ^ 2) = Real.pi := by
  have hp : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcast := referenceDensityBubbleUVIntervalIntegral_complex_ofReal hp
    (fun θ : ℝ => Real.cos θ ^ 2)
  calc
    _ = ∫ θ in (-Real.pi)..Real.pi, ((Real.cos θ ^ 2 : ℝ) : ℂ) := by
      congr 1
      funext θ
      simp
    _ = (∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 2 : ℝ) := hcast
    _ = Real.pi := by simp [integral_cos_sq]

private theorem referenceDensityBubbleUVSinSq_intervalIntegral :
    (∫ θ in (-Real.pi)..Real.pi, (Real.sin θ : ℂ) ^ 2) = Real.pi := by
  have hp : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcast := referenceDensityBubbleUVIntervalIntegral_complex_ofReal hp
    (fun θ : ℝ => Real.sin θ ^ 2)
  calc
    _ = ∫ θ in (-Real.pi)..Real.pi, ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
      congr 1
      funext θ
      simp
    _ = (∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2 : ℝ) := hcast
    _ = Real.pi := by simp [integral_sin_sq]

private theorem referenceDensityBubbleUVCross_intervalIntegral :
    (∫ θ in (-Real.pi)..Real.pi,
      (Real.cos θ : ℂ) * (Real.sin θ : ℂ)) = 0 := by
  have hp : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcast := referenceDensityBubbleUVIntervalIntegral_complex_ofReal hp
    (fun θ : ℝ => Real.cos θ * Real.sin θ)
  have hreal :
      (∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.sin θ) = 0 := by
    calc
      _ = ∫ θ in (-Real.pi)..Real.pi, Real.sin θ * Real.cos θ := by
        congr 1
        funext θ
        ring
      _ = 0 := by simp [integral_sin_mul_cos₁]
  calc
    _ = ∫ θ in (-Real.pi)..Real.pi,
        ((Real.cos θ * Real.sin θ : ℝ) : ℂ) := by
      congr 1
      funext θ
      simp
    _ = (∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.sin θ : ℝ) := hcast
    _ = 0 := by rw [hreal]; simp

private theorem referenceDensityBubbleUVAngularPolynomial_intervalIntegral
    (a b d : ℂ) :
    (∫ θ in (-Real.pi)..Real.pi,
      a * (Real.cos θ : ℂ) ^ 2 + b * (Real.sin θ : ℂ) ^ 2 +
        d * (Real.cos θ : ℂ) * (Real.sin θ : ℂ)) = Real.pi * a + Real.pi * b := by
  have hfirst : IntervalIntegrable
      (fun θ : ℝ => a * (Real.cos θ : ℂ) ^ 2 + b * (Real.sin θ : ℂ) ^ 2)
      volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hsecond : IntervalIntegrable
      (fun θ : ℝ => d * (Real.cos θ : ℂ) * (Real.sin θ : ℂ))
      volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcos : IntervalIntegrable
      (fun θ : ℝ => a * (Real.cos θ : ℂ) ^ 2) volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hsin : IntervalIntegrable
      (fun θ : ℝ => b * (Real.sin θ : ℂ) ^ 2) volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcross :
      (∫ θ in (-Real.pi)..Real.pi,
        d * (Real.cos θ : ℂ) * (Real.sin θ : ℂ)) =
        d * (∫ θ in (-Real.pi)..Real.pi,
          (Real.cos θ : ℂ) * (Real.sin θ : ℂ)) := by
    calc
      _ = ∫ θ in (-Real.pi)..Real.pi,
          d * ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) := by
        congr 1
        funext θ
        ring
      _ = _ := intervalIntegral.integral_const_mul d _
  rw [intervalIntegral.integral_add hfirst hsecond,
    intervalIntegral.integral_add hcos hsin,
    intervalIntegral.integral_const_mul a,
    intervalIntegral.integral_const_mul b,
    referenceDensityBubbleUVCosSq_intervalIntegral,
    referenceDensityBubbleUVSinSq_intervalIntegral,
    hcross,
    referenceDensityBubbleUVCross_intervalIntegral]
  ring

private theorem referenceDensityBubbleUVSetIntegral_eq_intervalIntegral
    (f : ℝ → ℂ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi, f θ) =
      ∫ θ in (-Real.pi)..Real.pi, f θ := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (μ := volume) (f := f)
      (by linarith [Real.pi_pos])]

/-- The angular integral selects the opposite-chirality Dirac symbol. -/
theorem referenceDensityBubbleUVAngularFactor_integral
    (ω : Bool) (p : ℤ × ℤ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      referenceDensityBubbleUVAngularFactor ω p θ) =
      -(Real.pi : ℂ) * referenceDensityDiracDispersion (!ω)
        (((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) := by
  cases ω
  · have hpoly (θ : ℝ) : referenceDensityBubbleUVAngularFactor false p θ =
        (Complex.I * (p.1 : ℂ)) * (Real.cos θ : ℂ) ^ 2 +
          (-(p.2 : ℂ)) * (Real.sin θ : ℂ) ^ 2 +
          (-(p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
            (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by
      simp [referenceDensityBubbleUVAngularFactor, referenceDensityDiracDispersion]
      ring
    calc
      _ = ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          (Complex.I * (p.1 : ℂ)) * (Real.cos θ : ℂ) ^ 2 +
            (-(p.2 : ℂ)) * (Real.sin θ : ℂ) ^ 2 +
            (-(p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
              (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by
        congr 1
        funext θ
        exact hpoly θ
      _ = ∫ θ in (-Real.pi)..Real.pi,
          (Complex.I * (p.1 : ℂ)) * (Real.cos θ : ℂ) ^ 2 +
            (-(p.2 : ℂ)) * (Real.sin θ : ℂ) ^ 2 +
            (-(p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
              (Real.cos θ : ℂ) * (Real.sin θ : ℂ) :=
        referenceDensityBubbleUVSetIntegral_eq_intervalIntegral _
      _ = Real.pi * (Complex.I * (p.1 : ℂ)) +
            Real.pi * (-(p.2 : ℂ)) :=
        referenceDensityBubbleUVAngularPolynomial_intervalIntegral _ _ _
      _ = _ := by
        simp [referenceDensityDiracDispersion]
        ring

  · have hpoly (θ : ℝ) : referenceDensityBubbleUVAngularFactor true p θ =
        (Complex.I * (p.1 : ℂ)) * (Real.cos θ : ℂ) ^ 2 +
          (p.2 : ℂ) * (Real.sin θ : ℂ) ^ 2 +
          ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
            (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by
      simp [referenceDensityBubbleUVAngularFactor, referenceDensityDiracDispersion]
      ring
    calc
      _ = ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          (Complex.I * (p.1 : ℂ)) * (Real.cos θ : ℂ) ^ 2 +
            (p.2 : ℂ) * (Real.sin θ : ℂ) ^ 2 +
            ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
              (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by
        congr 1
        funext θ
        exact hpoly θ
      _ = ∫ θ in (-Real.pi)..Real.pi,
          (Complex.I * (p.1 : ℂ)) * (Real.cos θ : ℂ) ^ 2 +
            (p.2 : ℂ) * (Real.sin θ : ℂ) ^ 2 +
            ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
              (Real.cos θ : ℂ) * (Real.sin θ : ℂ) :=
        referenceDensityBubbleUVSetIntegral_eq_intervalIntegral _
      _ = Real.pi * (Complex.I * (p.1 : ℂ)) +
            Real.pi * (p.2 : ℂ) :=
        referenceDensityBubbleUVAngularPolynomial_intervalIntegral _ _ _
      _ = _ := by
        simp [referenceDensityDiracDispersion]
        ring

/-- The transition profile has the universal radial moment needed by the UV bubble. -/
theorem referenceDensityBubbleUVRadialFactor_integral (c : ℝ) (hc : 0 < c) :
    (∫ r in Set.Ioi 0, referenceDensityBubbleUVRadialFactor c r) =
      3 / (4 * c ^ 2) := by
  let a : ℝ := 1 / c
  let b : ℝ := 2 / c
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    exact (div_le_div_iff₀ hc hc).2 (by nlinarith [hc])
  let F : ℝ → ℝ := fun r => 4 / 3 + r ^ 2 * (-(c ^ 2 / 3))
  let G : ℝ → ℝ := fun u => Real.smoothTransition u * deriv Real.smoothTransition u
  have harg (r : ℝ) : (4 - (c * r) ^ 2) / 3 = F r := by
    dsimp [F]
    ring
  have hFderiv (r : ℝ) : HasDerivAt F (-(2 / 3 : ℝ) * c ^ 2 * r) r := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hmul := hpow.mul_const (-(c ^ 2 / 3))
    have hsum := (hasDerivAt_const r (4 / 3 : ℝ)).add hmul
    convert hsum using 1 <;> ring
  have hFderivCont : ContinuousOn (fun r : ℝ => -(2 / 3 : ℝ) * c ^ 2 * r)
      (Set.uIcc a b) := by
    fun_prop
  have hTcontDiffOne : ContDiff ℝ 1 Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hTderivContinuous : Continuous (deriv Real.smoothTransition) :=
    hTcontDiffOne.continuous_deriv_one
  have hGcont : Continuous G := by
    dsimp [G]
    exact Real.smoothTransition.continuous.mul hTderivContinuous
  have hTderiv (u : ℝ) : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition u) u :=
    (Real.smoothTransition.contDiffAt (x := u) (n := 1)).differentiableAt_one.hasDerivAt
  have hTderivCont : ContinuousOn (deriv Real.smoothTransition) (Set.uIcc 0 1) :=
    hTderivContinuous.continuousOn
  have hTsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := 1) (f := Real.smoothTransition)
    (f' := deriv Real.smoothTransition) (g := fun x : ℝ => x)
    (fun x _ => hTderiv x) hTderivCont continuous_id
  have hT0 : Real.smoothTransition 0 = 0 :=
    Real.smoothTransition.zero_of_nonpos (le_refl 0)
  have hT1 : Real.smoothTransition 1 = 1 :=
    Real.smoothTransition.one_of_one_le (le_refl 1)
  have hTmoment :
      (∫ u in (0 : ℝ)..1, G u) = (1 / 2 : ℝ) := by
    have hTsub' := hTsub
    rw [hT0, hT1, integral_id] at hTsub'
    simpa [G] using hTsub'
  have hTreverse :
      (∫ u in (1 : ℝ)..0, G u) = -(1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_symm, hTmoment]
  have hFa : F a = 1 := by
    dsimp [F, a]
    field_simp [hc.ne']
    ring
  have hFb : F b = 0 := by
    dsimp [F, b]
    field_simp [hc.ne']
    ring
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := a) (b := b) (f := F)
    (f' := fun r => -(2 / 3 : ℝ) * c ^ 2 * r) (g := G)
    (fun r _ => hFderiv r) hFderivCont hGcont
  have hpoint (r : ℝ) : referenceDensityBubbleUVRadialFactor c r =
      (-(3 / (2 * c ^ 2) : ℝ)) *
        (G (F r) * (-(2 / 3 : ℝ) * c ^ 2 * r)) := by
    dsimp [referenceDensityBubbleUVRadialFactor, G]
    rw [harg]
    field_simp [hc.ne']
  have hradialInterval :
      (∫ r in a..b, referenceDensityBubbleUVRadialFactor c r) =
        3 / (4 * c ^ 2) := by
    calc
      _ = ∫ r in a..b,
          (-(3 / (2 * c ^ 2) : ℝ)) *
            (G (F r) * (-(2 / 3 : ℝ) * c ^ 2 * r)) := by
        apply intervalIntegral.integral_congr
        intro r _
        exact hpoint r
      _ = (-(3 / (2 * c ^ 2) : ℝ)) *
          ∫ r in a..b, G (F r) * (-(2 / 3 : ℝ) * c ^ 2 * r) :=
        intervalIntegral.integral_const_mul _ _
      _ = (-(3 / (2 * c ^ 2) : ℝ)) * ∫ u in F a..F b, G u := by
        have hsub' :
            (∫ r in a..b, G (F r) * (-(2 / 3 : ℝ) * c ^ 2 * r)) =
              ∫ u in F a..F b, G u := by
          simpa [Function.comp_def] using hsub
        rw [hsub']
      _ = 3 / (4 * c ^ 2) := by
        rw [hFa, hFb, hTreverse]
        field_simp [hc.ne']
        ring
  have hzeroOutside : ∀ r ∈ Set.Ioi (0 : ℝ) \ Set.Icc a b,
      referenceDensityBubbleUVRadialFactor c r = 0 := by
    intro r hr
    have hrpos : 0 < r := hr.1
    have hrnot : r ∉ Set.Icc a b := hr.2
    by_cases hlow : a ≤ r
    · have hhigh : b < r := lt_of_not_ge (fun h => hrnot ⟨hlow, h⟩)
      have hcr : 2 < c * r := by
        have hb : c * b = 2 := by dsimp [b]; field_simp [hc.ne']
        rw [← hb]
        exact mul_lt_mul_of_pos_left hhigh hc
      have harglt : (4 - (c * r) ^ 2) / 3 < 0 := by
        have hsq : 4 < (c * r) ^ 2 := by
          have hpos : 0 < (c * r - 2) * (c * r + 2) :=
            mul_pos (by linarith) (by linarith)
          nlinarith
        nlinarith
      simp [referenceDensityBubbleUVRadialFactor,
        smoothTransition_deriv_eq_zero_of_lt_zero harglt]
    · have hlow' : r < a := lt_of_not_ge hlow
      have hcr : c * r < 1 := by
        have ha' : c * a = 1 := by dsimp [a]; field_simp [hc.ne']
        calc
          c * r < c * a := mul_lt_mul_of_pos_left hlow' hc
          _ = 1 := ha'
      have harggt : 1 < (4 - (c * r) ^ 2) / 3 := by
        have hsq : (c * r) ^ 2 < 1 := by
          have hpos : 0 < (1 - c * r) * (1 + c * r) :=
            mul_pos (by linarith) (by positivity)
          nlinarith
        nlinarith
      simp [referenceDensityBubbleUVRadialFactor,
        smoothTransition_deriv_eq_zero_of_one_lt harggt]
  have hsubset : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro r hr
    exact lt_of_lt_of_le ha hr.1
  have hset :
      (∫ r in Set.Ioi (0 : ℝ), referenceDensityBubbleUVRadialFactor c r) =
        ∫ r in Set.Icc a b, referenceDensityBubbleUVRadialFactor c r :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsubset
      hzeroOutside
  rw [hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  exact hradialInterval

/-- The cutoff-difference integral is the opposite-chirality Dirac symbol divided by the
finite-volume area normalization. -/
theorem referenceDensityBubbleUVIntegral_eq_scaledDirac
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) :
    ((L : ℂ) ^ 2)⁻¹ *
        (∫ z in referenceDensityBubbleUVBox L,
          referenceDensityBubbleUVIntegrand L ω p z) =
      referenceDensityDiracDispersion (!ω)
        (referenceDensityPeriodicComplexMomentum L p) /
        (4 * Real.pi : ℝ) := by
  let c : ℝ := 2 * Real.pi / L
  let C : ℂ := (-(4 / 3 : ℝ) * c : ℝ)
  let R : ℝ → ℂ := fun r => referenceDensityBubbleUVRadialFactor c r
  let A : ℝ → ℂ := referenceDensityBubbleUVAngularFactor ω p
  have hradcast :
      (∫ r in Set.Ioi (0 : ℝ), R r) = ((3 / (4 * c ^ 2) : ℝ) : ℂ) := by
    rw [show (fun r : ℝ => R r) = fun r =>
        (referenceDensityBubbleUVRadialFactor c r : ℂ) by
          funext r
          rfl,
      integral_complex_ofReal,
      referenceDensityBubbleUVRadialFactor_integral c (by dsimp [c]; positivity)]
  have hpolar :
      (∫ z in referenceDensityBubbleUVBox L,
        referenceDensityBubbleUVIntegrand L ω p z) =
        (C * (∫ r in Set.Ioi (0 : ℝ), R r)) *
          (∫ θ in Set.Ioo (-Real.pi) Real.pi, A θ) := by
    rw [referenceDensityBubbleUVIntegral_box_eq_univ L hL ω p,
      referenceDensityBubbleUVIntegral_eq_polar L hL ω p]
    change (∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        q.1 • referenceDensityBubbleUVIntegrand L ω p
          (MeasurableEquiv.finTwoArrow.symm (polarCoord.symm q))) = _
    calc
      _ = ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          C * (R q.1 * A q.2) := by
        apply setIntegral_congr_fun
          (measurableSet_Ioi.prod measurableSet_Ioo)
        intro q hq
        change q.1 • referenceDensityBubbleUVIntegrand L ω p
            (MeasurableEquiv.finTwoArrow.symm (polarCoord.symm q)) =
          C * (R q.1 * A q.2)
        have hqcoord :
            MeasurableEquiv.finTwoArrow.symm (polarCoord.symm q) =
              (![q.1 * Real.cos q.2, q.1 * Real.sin q.2] : Fin 2 → ℝ) := by
          ext i
          fin_cases i <;> simp [polarCoord, MeasurableEquiv.finTwoArrow]
        have hfactor := referenceDensityBubbleUVIntegrand_polar_factor
          L hL ω p q.1 q.2 hq.1
        rw [hqcoord]
        simpa [C, R, A, c, mul_assoc] using hfactor
      _ = C * ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          R q.1 * A q.2 := by
        rw [integral_const_mul]
      _ = (C * (∫ r in Set.Ioi (0 : ℝ), R r)) *
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, A θ := by
        have hprod :
            (∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
              R q.1 * A q.2) =
              (∫ r in Set.Ioi (0 : ℝ), R r) *
                ∫ θ in Set.Ioo (-Real.pi) Real.pi, A θ := by
          rw [Measure.volume_eq_prod ℝ ℝ]
          exact setIntegral_prod_mul R A
            (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
        rw [hprod]
        simp [mul_assoc]
  have hangle := referenceDensityBubbleUVAngularFactor_integral ω p
  have hcoordinate : referenceDensityPeriodicComplexMomentum L p =
      ((c : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) := by
    apply Complex.ext <;>
      simp [referenceDensityPeriodicComplexMomentum,
        referenceDensityPeriodicMomentum, c, Prod.smul_mk] <;> ring
  have hscaled (χ : Bool) :
      referenceDensityDiracDispersion χ
          (referenceDensityPeriodicComplexMomentum L p) =
        (c : ℂ) * referenceDensityDiracDispersion χ
          ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) := by
    rw [hcoordinate]
    cases χ <;> simp [referenceDensityDiracDispersion] <;> ring
  have hangle' :
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, A θ) =
        -(Real.pi : ℂ) * referenceDensityDiracDispersion (!ω)
          (((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) := by
    simpa [A] using hangle
  rw [hpolar, hradcast, hangle']
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hLcomplex : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hcLReal : L * c = 2 * Real.pi := by
    dsimp [c]
    field_simp [hL.ne']
    <;> ring
  have hcL : (L : ℂ) * (c : ℂ) = 2 * (Real.pi : ℂ) := by
    exact_mod_cast hcLReal
  have hcL2 : (L : ℂ) ^ 2 * (c : ℂ) ^ 2 =
      (4 * (Real.pi : ℂ) ^ 2) := by
    calc
      (L : ℂ) ^ 2 * (c : ℂ) ^ 2 = ((L : ℂ) * (c : ℂ)) ^ 2 := by rw [mul_pow]
      _ = (2 * (Real.pi : ℂ)) ^ 2 := by rw [hcL]
      _ = _ := by ring
  rw [hscaled]
  dsimp [C]
  push_cast
  field_simp [hc, hLcomplex]
  rw [hcL2]
  <;> ring

/-- The torus bubble has the explicit ultraviolet multiplier at each nonzero periodic momentum.
This is the transition-annulus polar evaluation, composed with the finite
Ward-sum Riemann limit. -/
theorem referenceDensityTorusBubble_tendsto_explicit
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    Tendsto (fun N => referenceDensityTorusBubble L hL N ω p) atTop
      (𝓝 (referenceDensityExplicitBubble L ω p)) := by
  have hratio := referenceDensityTorusBubble_tendsto_UVIntegral_ratio L hL ω p hp
  rw [referenceDensityBubbleUVIntegral_eq_scaledDirac L hL ω p] at hratio
  have hvalue :
      referenceDensityDiracDispersion (!ω)
          (referenceDensityPeriodicComplexMomentum L p) /
          (4 * Real.pi : ℝ) /
        referenceDensityDiracDispersion ω
          (referenceDensityPeriodicComplexMomentum L p) =
        referenceDensityExplicitBubble L ω p := by
    rw [referenceDensityExplicitBubble, div_div]
  rw [← hvalue]
  exact hratio

/-! ### Radial cutoff moment

```lean
theorem referenceDensityBubbleUVRadialFactor_integral (c : ℝ) (hc : 0 < c) :
    (∫ r in Set.Ioi 0, referenceDensityBubbleUVRadialFactor c r) =
      3 / (4 * c ^ 2)
```

- Scale: `c` is positive.
- Conclusion: substitution of the cutoff argument gives the universal radial moment.
 -/

/-! ### Explicit ultraviolet bubble limit

```lean
theorem referenceDensityTorusBubble_tendsto_explicit
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    Tendsto (fun N => referenceDensityTorusBubble L hL N ω p) atTop
      (𝓝 (referenceDensityExplicitBubble L ω p))
```

- Torus size: `L` is the side length, with positivity `hL`.
- Chirality and external mode: `ω` and `p` select the bubble; `hp` supplies nonzero momentum.
- Conclusion: the finite torus bubbles converge to the explicit opposite-chirality symbol divided
  by `4π` and the external Dirac symbol, as defined by `referenceDensityExplicitBubble`.
 -/

/-! ### Supporting statement — normalized cutoff integral

```lean
theorem referenceDensityBubbleUVIntegral_eq_scaledDirac
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) :
    ((L : ℂ) ^ 2)⁻¹ *
        (∫ z in referenceDensityBubbleUVBox L,
          referenceDensityBubbleUVIntegrand L ω p z) =
      referenceDensityDiracDispersion (!ω)
        (referenceDensityPeriodicComplexMomentum L p) /
        (4 * Real.pi : ℝ)
```

- Torus size: `L` is positive via `hL`.
- Momentum and chirality: `ω` and `p` select the angular factor and its opposite-chirality
  Dirac symbol.
- Conclusion: polar coordinates split the transition integral into the radial moment and angular
  integral, yielding the finite-volume-normalized scaled symbol.
 -/

end TiltedIsing.Impl.RG
