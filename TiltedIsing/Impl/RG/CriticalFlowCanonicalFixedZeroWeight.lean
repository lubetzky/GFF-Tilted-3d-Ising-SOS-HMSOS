-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroExactChart
import all TiltedIsing.Impl.RG.CoefficientRgFixedZeroWeightBudget
import Mathlib.Tactic

/-! # Identifying a fixed-weight member in the prescribed-zero weight chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- On a prescribed liquid Fermi point the symbol value determines the
normalized weight triple. The kernel is the ray of free weights with
that zero, and motion along this positive ray strictly increases the
maximum. This identifies the trial weight of the fixed-zero chart with
a supplied canonical weight whenever their dressed zeros and jets
agree (Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgFixedZeroWeight_eq_of_symbol_eq
    (ρ : OpenDensitySimplex) {w v : LiquidHoneycombWeights}
    (h : kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ) =
      kasteleynSymbol v (coefficientRgOrientedFermiMomentum ρ)) : w = v := by
  let p := coefficientRgOrientedFermiMomentum ρ
  let u := coefficientRgOrientedFreeWeights ρ
  let t := (w.c - v.c) / u.c
  have hfree : kasteleynSymbol u p = 0 := by
    change kasteleynSymbol u (coefficientRgOrientedFermiMomentum ρ) = 0
    rw [← (coefficientRgOrientedFreeWeights_roots ρ).1]
    exact kasteleynSymbol_liquidRootPlus_zero u
  have hc : w.c - v.c = t * u.c := ((div_mul_cancel₀ _ u.c_pos.ne').symm)
  have hc' : (w.c : ℂ) - (v.c : ℂ) = (t : ℂ) * (u.c : ℂ) := by exact_mod_cast hc
  let a := w.a - v.a - t * u.a
  let b := w.b - v.b - t * u.b
  let E := Complex.exp (Complex.I * (p.1 : ℂ))
  have hab : (a : ℂ) + (b : ℂ) * E = 0 := by
    change kasteleynSymbol w p = kasteleynSymbol v p at h
    simp only [kasteleynSymbol] at h hfree
    dsimp only [a, b, E]
    push_cast
    linear_combination h - (t : ℂ) * hfree -
      Complex.exp (Complex.I * (p.2 : ℂ)) * hc'
  have hE : E.im = Real.sin p.1 := by
    dsimp only [E]
    rw [mul_comm, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  have hb : b = 0 := by
    have him := congrArg Complex.im hab
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, hE, Complex.zero_im] at him
    exact (mul_eq_zero.mp him).resolve_right (fixedZeroPlusSine_pos ρ).ne'
  have ha : a = 0 := by
    simpa only [hb, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_eq_zero] using hab
  have hmax (w v : LiquidHoneycombWeights) (r : ℝ)
      (hA : w.a - v.a = r * u.a) (hB : w.b - v.b = r * u.b) (hC : w.c - v.c = r * u.c) :
      r ≤ 0 := by
    by_contra! hr
    have hA' : v.a < w.a := by linarith [mul_pos hr u.a_pos]
    have hB' : v.b < w.b := by linarith [mul_pos hr u.b_pos]
    have hC' : v.c < w.c := by linarith [mul_pos hr u.c_pos]
    have he := max_lt_max hA' (max_lt_max hB' hC')
    rw [w.max_eq_one, v.max_eq_one] at he
    exact (lt_irrefl _ he)
  have hA : w.a - v.a = t * u.a := sub_eq_zero.mp ha
  have hB : w.b - v.b = t * u.b := sub_eq_zero.mp hb
  have h₁ := hmax w v t hA hB hc
  have h₂ := hmax v w (-t) (by linarith) (by linarith) (by linarith)
  have ht : t = 0 := by linarith
  rw [ht, zero_mul] at hA hB hc
  have hwa := sub_eq_zero.mp hA
  have hwb := sub_eq_zero.mp hB
  have hwc := sub_eq_zero.mp hc
  cases w
  cases v
  dsimp only at hwa hwb hwc
  subst_vars
  rfl

/-- The quantitative prescribed-zero estimate also holds for a canonical
weight that was fixed before matching. Once its dressed positive zero is
in the compact density chart, the symbol value identifies the same trial
weight and hence the same physical setup (Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgCanonicalDressedC3Deviation_of_prescribedPoint
    (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ cap > (0 : ℝ), ∀ (s : {u : ℝ // 0 < u}) (b : ℝ),
      s.val ≤ cap → 0 < b → b ≤ cap →
      ∃ C > (0 : ℝ), ∀ (ρ : K) (w : LiquidHoneycombWeights) (y : DressedSourceParameter s.val b),
        let B := kasteleynDressedDispersionSourceData w
        ∀ (hy : y.val ∈ physicalParameterChartDomain B.chart.D (B.chart.p 0)
          (B.chart.simpleZero 0) s),
        let P := dressedSourceSetupAt B s y.val hy
        physicalDispersionPlusPoint P =
          physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ) →
        (∀ k ∈ momentumSquare, physicalDressedDispersion P k = 0 ↔
          k = coefficientRgOrientedFermiMomentum ρ ∨ k = -coefficientRgOrientedFermiMomentum ρ) ∧
        ∀ j : ℕ, j ≤ 3 → ∀ k ∈ momentumSquare,
          coefficientRgLiquidWeightRatioDistance w ρ +
            CoefficientRgDressedDispersionC3Deviation P ρ j k ≤
              C * physicalChartParameterNorm y.val := by
  obtain ⟨r, _, W, _, _, cap, hcap, htrial⟩ := coefficientRgFixedZeroExactChart_of_isCompact K hK
  refine ⟨cap, hcap, fun s b hs hb hble => ?_⟩
  obtain ⟨C, hC, htrial⟩ := htrial s b hs hb hble
  refine ⟨C, hC, ?_⟩
  intro ρ w y B hy P hp
  obtain ⟨z, _, hy', hp', _, hzeros, hdeviation⟩ := htrial ρ y
  let w' := W (ρ, z)
  let B' := kasteleynDressedDispersionSourceData w'
  let P' := dressedSourceSetupAt B' s y.val hy'
  have hvalue : kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ) = (s.val : ℂ) * y.val.1 := by
    have he := (physicalParameterLocalInverseData P.D P.p0 P.hp0).rightInverse _ hy
    change P.D.μ (physicalDispersionPlusPoint P) = (s.val : ℂ) * y.val.1 at he
    rw [hp] at he
    exact (kasteleynBareDispersion_plane w _).symm.trans he
  have hvalue' : kasteleynSymbol w' (coefficientRgOrientedFermiMomentum ρ) = (s.val : ℂ) * y.val.1 := by
    have he := (physicalParameterLocalInverseData P'.D P'.p0 P'.hp0).rightInverse _ hy'
    change physicalDispersionPlusPoint P' = _ at hp'
    change P'.D.μ (physicalDispersionPlusPoint P') = (s.val : ℂ) * y.val.1 at he
    rw [hp'] at he
    exact (kasteleynBareDispersion_plane w' _).symm.trans he
  have heq := coefficientRgFixedZeroWeight_eq_of_symbol_eq ρ (hvalue.trans hvalue'.symm)
  subst w
  exact ⟨hzeros, hdeviation⟩

end TiltedIsing.Impl.RG.Packet3
