-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCalibratedAnalytic
public import TiltedIsing.Impl.Reference.WardClosing

/-! # The canonical prefactor of the adapted equal-label Ward value -/

public section

open Filter MeasureTheory Metric Set

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The canonical chiral quotient has a continuous nonvanishing prefactor
at the origin on any disc that carries the calibrated analytic test. -/
theorem testedWardCanonicalPrefactor_on_disc
    (D : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters) {r : ℝ}
    (hCap : r ≤ ‖(((4 * Real.pi : ℝ) : ℂ) * ((packet7C3Parameters D).discriminant : ℂ))‖ / 2)
    (hDensityNZ : ∀ w g, g ∈ ball (0 : ℂ) r → packet7C3WardInitialDensity D g w ≠ 0)
    (hAnalytic : ∀ (w : ℤˣ) (φ : (ℝ × ℝ) → ℂ), Continuous φ → HasCompactSupport φ →
      AnalyticOnNhd ℂ (packet7C3WardTestedPlaneValue D P w w φ) (ball 0 r)) :
    ∀ w : ℤˣ, ∃ A : ℂ → (ℝ × ℝ) → ℂ,
      (∀ g ∈ ball (0 : ℂ) r, Continuous (A g) ∧ A g 0 ≠ 0) ∧
      ∀ (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
        let χ : ℝ := ((w : ℤˣ) : ℤ)
        let ward g := ∫ p, φ p • (A g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p))
        (∀ g, ward g = packet7C3WardTestedPlaneValue D P w w (fun p => (φ p : ℂ)) g) ∧
          AnalyticOnNhd ℂ ward (ball 0 r) := by
  let G := packet7C3Parameters D
  let b : ℂ := (4 * Real.pi : ℝ)
  let Δ : ℂ := G.discriminant
  let c : ℂ := ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹
  let τ (g : ℂ) := -g / (b * Δ)
  let v (p : ℝ × ℝ) : ℂ := referenceLatticeWardGaussianWidthWeight 1 0 p
  have hbΔ : b * Δ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.ofReal_ne_zero.mpr G.discriminant_pos.ne')
  have hDiscCap : r ≤ ‖b * Δ‖ / 2 := hCap
  have hR : 0 < ‖b * Δ‖ := norm_pos_iff.mpr hbΔ
  have hvr (p : ℝ × ℝ) : ‖v p‖ ≤ 1 := by
    simp only [v, referenceLatticeWardGaussianWidthWeight, Complex.norm_real, Prod.fst_zero,
      Prod.snd_zero, zero_mul, add_zero, neg_zero, zero_sub, one_pow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  have hv : Continuous v := by
    unfold v referenceLatticeWardGaussianWidthWeight
    fun_prop
  have hDen (g : ℂ) (hg : g ∈ ball (0 : ℂ) r) (p : ℝ × ℝ) :
      1 - τ g ^ 2 * v p ^ 2 ≠ 0 := by
    have ht : ‖τ g‖ < 1/2 := by
      dsimp only [τ]
      rw [norm_div, norm_neg, div_lt_iff₀ hR]
      exact (mem_ball_zero_iff.mp hg).trans_le hDiscCap |>.trans_eq (by ring)
    have hProd : ‖τ g ^ 2 * v p ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hvr p) 2)
        (by positivity)).trans_lt ?_
      rw [one_pow, mul_one]
      exact (pow_lt_pow_left₀ ht (norm_nonneg _) (by decide : 2 ≠ 0)).trans (by norm_num)
    intro he
    rw [(sub_eq_zero.mp he).symm, norm_one] at hProd
    exact (lt_irrefl _ hProd)
  intro w
  let A (g : ℂ) (p : ℝ × ℝ) :=
    (c * (b * Δ * packet7C3WardInitialDensity D g w ^ 2)⁻¹) / (1 - τ g ^ 2 * v p ^ 2)
  refine ⟨A, ?_, ?_⟩
  · intro g hg
    have hcal := hDensityNZ w g hg
    have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    exact ⟨continuous_const.div (continuous_const.sub (continuous_const.mul (hv.pow 2))) (hDen g hg),
      div_ne_zero (mul_ne_zero hc (inv_ne_zero (mul_ne_zero hbΔ (pow_ne_zero _ hcal)))) (hDen g hg 0)⟩
  · intro φ hφ hCompact χ ward
    let S := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
    have hWidth := referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
    have hs : (G.sqrtDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.sqrtDisc_pos.ne'
    have hSym (p : ℝ × ℝ) :
        star (G.dispersion w (G.chart p)) / G.dispersion w (G.chart p) =
          star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p := by
      have hChart : G.dispersion w (G.chart p) = (G.sqrtDisc : ℂ) * canonicalWardSymbol χ p := by
        rw [G.dispersion_chart]
        simp only [canonicalWardSymbol, χ, Complex.ofReal_intCast]
        congr 1
        ring
      rw [hChart, star_mul]
      simp only [Complex.star_def, map_ofNat, Complex.conj_ofReal]
      by_cases h : canonicalWardSymbol χ p = 0
      · simp [h]
      · field_simp
        <;> ring
    have hEq (g : ℂ) : ward g = packet7C3WardTestedPlaneValue D P w w (fun p => (φ p : ℂ)) g := by
      unfold ward packet7C3WardTestedPlaneValue
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [ite_true, Complex.real_smul]
      rw [show (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one).adaptedPotentialFourier p = v p from hWidth p,
        hSym p]
      simp only [A, c, b, Δ, G, τ]
      ring
    refine ⟨hEq, ?_⟩
    have hSupport : Function.support (fun p => (φ p : ℂ)) = Function.support φ :=
      Set.ext fun p => by simp [Function.mem_support]
    have hCompact' : HasCompactSupport (fun p => (φ p : ℂ)) := by
      simpa only [HasCompactSupport, tsupport, hSupport] using hCompact
    have hHol := hAnalytic w (fun p => (φ p : ℂ))
      (Complex.continuous_ofReal.comp hφ) hCompact'
    exact hHol.congr isOpen_ball fun g _ => (hEq g).symm

/-- The calibrated equal-label plane value gives the canonical Ward
prefactor on a common complex disc. Its tested analytic value uses the
same initial density in both labels. -/
theorem testedWardCanonicalPrefactor_of_initialDensity
    (D : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters)
    (hDensity : ∀ w, AnalyticAt ℂ (fun g => packet7C3WardInitialDensity D g w) 0) :
    ∃ r > 0, ∀ w : ℤˣ, ∃ A : ℂ → (ℝ × ℝ) → ℂ,
      (∀ g ∈ ball (0 : ℂ) r, Continuous (A g) ∧ A g 0 ≠ 0) ∧
      ∀ (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
        let χ : ℝ := ((w : ℤˣ) : ℤ)
        let ward g := ∫ p, φ p • (A g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p))
        (∀ g, ward g = packet7C3WardTestedPlaneValue D P w w (fun p => (φ p : ℂ)) g) ∧
          AnalyticOnNhd ℂ ward (ball 0 r) := by
  obtain ⟨r₀, hr₀, hNZ, hHol⟩ := packet7C3WardTestedPlaneValue_analytic_of_initialDensity D P hDensity
  let B : ℂ := ((4 * Real.pi : ℝ) : ℂ) * ((packet7C3Parameters D).discriminant : ℂ)
  have hB : 0 < ‖B‖ := norm_pos_iff.mpr (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.ofReal_ne_zero.mpr (packet7C3Parameters D).discriminant_pos.ne'))
  let r := min r₀ (‖B‖ / 2)
  have hSub : ball (0 : ℂ) r ⊆ ball 0 r₀ := ball_subset_ball (min_le_left ..)
  exact ⟨r, lt_min hr₀ (half_pos hB), testedWardCanonicalPrefactor_on_disc D P
    (min_le_right ..) (fun w g hg => hNZ g (hSub hg) w)
    (fun w φ hφ hc => (hHol w w φ hφ hc).mono hSub)⟩

end TiltedIsing.Impl.Reference.Packet7R1
