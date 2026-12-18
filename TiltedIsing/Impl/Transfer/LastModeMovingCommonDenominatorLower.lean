-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCommonRemainderJets
import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedCompact
public import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-! # Uniform annular lower bounds for the actual matched chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem lastMode_adaptedBall_nearerCenter
    (D : AdaptedInfraredCutoffData) (ν : Fin 2) (q : ℝ × ℝ)
    (hq : ‖q‖ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ * D.shell.dStar.1) :
    min (dist (rgFourierProjection (D.shell.p ν + q)) (rgFourierProjection (D.shell.p 0)))
      (dist (rgFourierProjection (D.shell.p ν + q)) (rgFourierProjection (D.shell.p 1))) = ‖q‖ := by
  let p n := rgFourierProjection (D.shell.p n)
  let k := rgFourierProjection (D.shell.p ν + q)
  have hnear : dist k (p ν) = ‖q‖ :=
    rgFourierProjection_dist_eq_norm_of_le_pi _ _ (hq.trans (lastMode_adaptedCutoff_radius_lt_pi D).le)
  let a := physicalTorusChartDifference (D.shell.p 0) (D.shell.p 1)
  have ha : ‖a‖ = dist (p 0) (p 1) := by
    dsimp only [a, p]
    rw [← lastModeCenteredMomentum_projection_sub, lastModeCenteredMomentum_norm_sub]
  have hdist : momentumTorusDistance (D.shell.p 0) (D.shell.p 1) ≤ momentumNorm a := by
    apply csInf_le
    · exact ⟨0, fun r ⟨m, n, hr⟩ => hr ▸ momentumNorm_nonneg _⟩
    · exact ⟨⌊((D.shell.p 0).1 - (D.shell.p 1).1 + Real.pi) / (2 * Real.pi)⌋,
        ⌊((D.shell.p 0).2 - (D.shell.p 1).2 + Real.pi) / (2 * Real.pi)⌋, rfl⟩
  have hdist' : momentumTorusDistance (D.shell.p 0) (D.shell.p 1) ≤ 2 * dist (p 0) (p 1) := by
    refine hdist.trans ((momentumNorm_le_sqrt_two_mul_productNorm a).trans ?_)
    rw [ha]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) dist_nonneg
  have hsep : 2 * ‖q‖ < dist (p 0) (p 1) := by
    have hmargin := D.adapted_separation_margin
    change 2 * D.shell.dStar.1 * ‖D.A.symm.toContinuousLinearMap‖ < _ at hmargin
    rw [mul_right_comm] at hmargin
    linarith [norm_nonneg q]
  change min (dist k (p 0)) (dist k (p 1)) = ‖q‖
  fin_cases ν
  · change dist k (p 0) = ‖q‖ at hnear
    have ht := dist_triangle (p 0) k (p 1)
    rw [dist_comm (p 0) k, hnear] at ht
    rw [min_eq_left, hnear]
    linarith only [hnear, ht, hsep]
  · change dist k (p 1) = ‖q‖ at hnear
    have ht := dist_triangle (p 0) k (p 1)
    rw [dist_comm (p 0) k, hnear] at ht
    rw [min_eq_right, hnear]
    linarith only [hnear, ht, hsep]

/-- Convert a physical two-zero lower bound to the scale-one closed annulus. -/
theorem lastMode_normalizedDispersion_lower_of_globalLower
    (D : AdaptedInfraredCutoffData) (U c₀ : ℝ) (hU : 0 < U) (hc₀ : 0 < c₀)
    (hA : ‖D.A.toContinuousLinearMap‖ ≤ U)
    (hglobal : ∀ x, c₀ * min
      (dist (rgFourierProjection x) (rgFourierProjection (D.shell.p 0)))
      (dist (rgFourierProjection x) (rgFourierProjection (D.shell.p 1))) ≤ ‖D.shell.D x‖)
    (j : ℕ) (ν : Fin 2) (u : ℝ × ℝ) (hu : u ∈ criticalRescaledAnnulus D) :
    c₀ / (2 * (Real.sqrt 2 * U)) ≤ ‖adaptedNormalizedRescaledDispersion D j ν u‖ := by
  have hTwo : 0 < Real.sqrt 2 := by positivity
  let s := infraredScale D.shell j
  let q := s • u
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hAu : ‖D.A u‖ ≤ U * ‖u‖ :=
    (D.A.toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hUlower : (2 * (Real.sqrt 2 * U))⁻¹ ≤ ‖u‖ := by
    have h := hu.1.trans ((momentumNorm_le_sqrt_two_mul_productNorm (D.A u)).trans
      (mul_le_mul_of_nonneg_left hAu hTwo.le))
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith only [h]
  have hInv : ‖u‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A u) := by
    calc
      ‖u‖ = ‖D.A.symm (D.A u)‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A u‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left (momentumProductNorm_le _) (norm_nonneg _)
  have hq : ‖q‖ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ * D.shell.dStar.1 := by
    change ‖s • u‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have hu' := hInv.trans (mul_le_mul_of_nonneg_left hu.2 (norm_nonneg _))
    calc
      s * ‖u‖ ≤ D.shell.dStar.1 * (‖D.A.symm.toContinuousLinearMap‖ * 2) :=
        mul_le_mul (infraredScale_le_dStar D.shell j) hu' (norm_nonneg _) D.shell.dStar.property.le
      _ = _ := by ring
  have hz := hglobal (D.shell.p ν + q)
  rw [lastMode_adaptedBall_nearerCenter D ν q hq] at hz
  change c₀ * ‖q‖ ≤ ‖localDispersion D.shell ν q‖ at hz
  change _ ≤ ‖localDispersion D.shell ν q / (s : ℂ)‖
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, le_div_iff₀ hs]
  change c₀ * ‖s • u‖ ≤ ‖localDispersion D.shell ν q‖ at hz
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hz
  calc
    _ = c₀ * (s * (2 * (Real.sqrt 2 * U))⁻¹) := by ring
    _ ≤ c₀ * (s * ‖u‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUlower hs.le) hc₀.le
    _ ≤ _ := hz

/-- The unabsorbed scale-one denominator is bounded below on the entire
closed annulus, uniformly over the exact-zero family at the physical
matched outer scale (the proof of Lemma 5.18 [`lem:infrared-covariance`]; §5.4.2 [`sec:critical-flow`]). -/
theorem lastMode_uniformMatchedNormalizedDispersion_lower
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ j ν u, u ∈ criticalRescaledAnnulus M.infrared →
        c ≤ ‖adaptedNormalizedRescaledDispersion M.infrared j ν u‖ := by
  obtain ⟨c₀, hc₀, hlower⟩ := rgDressedFourierDispersion_globalLower_uniform F
  let U := 2 * (dressedSourceChartControl F.source).matrixBound
  have hU : 0 < U := mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos
  refine ⟨c₀ / (2 * (Real.sqrt 2 * U)), by positivity, ?_⟩
  intro a β δ w Dk M hP j ν u hu
  have hA : ‖M.infrared.A.toContinuousLinearMap‖ ≤ U := by
    rw [lastMode_matchedAdaptedCoordinateEquiv_eq F a M hP]
    exact F.toSmall.adaptedCoordinateEquiv_norm_le a
  apply lastMode_normalizedDispersion_lower_of_globalLower _ U c₀ hU hc₀ hA _ j ν u hu
  intro x
  have hz := hlower a (rgFourierProjection x)
  change c₀ * min
    (dist (rgFourierProjection x) (rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup a))))
    (dist (rgFourierProjection x) (rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup a)))) ≤ _ at hz
  rwa [← hP, ← M.plus_eq, ← M.minus_eq, ← M.center_eq.1, ← M.center_eq.2,
    rgDressedFourierDispersion_projection, ← M.infrared_symbol_eq] at hz

/-- The two running regimes use a common lower bound whenever the cutoff,
the normalized remainder and the bare annular denominator have common bounds. -/
theorem lastMode_runningDenominator_lower_of_chartBounds
    {ι : Type*} (charts : ι → AdaptedInfraredCutoffData) (Cχ AE δN : ℝ)
    (hCχ : 0 < Cχ) (hAE : 0 < AE) (hδN : 0 < δN)
    (hχ : ∀ i u, |(charts i).shell.chi ((charts i).A u)| ≤ Cχ)
    (hE : ∀ i j ν u, u ∈ criticalRescaledAnnulus (charts i) →
      ‖normalizedRescaledDispersionRemainder (charts i).shell j ν u‖ ≤ AE)
    (hN : ∀ i j ν u, u ∈ criticalRescaledAnnulus (charts i) →
      δN ≤ ‖adaptedNormalizedRescaledDispersion (charts i) j ν u‖) :
    ∃ ε₀ t₀ d : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < t₀ ∧ 0 < d ∧
      ∀ i, let D := charts i
      ∀ j ν z μ, |z| ≤ ε₀ → CriticalRunningRegime D j ε₀ t₀ μ →
      ∀ u ∈ criticalRescaledAnnulus D,
        d ≤ ‖criticalRescaledRunningDenominator D j ν z μ u‖ := by
  let ε₀ := min (1 / 2) (min (1 / (2 * (Cχ + 1))) (δN / (6 * (Cχ + 2))))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀h : ε₀ ≤ 1 / 2 := min_le_left _ _
  have hε₀χ : ε₀ * Cχ ≤ 1 / 2 := by
    have h1 : ε₀ ≤ 1 / (2 * (Cχ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc
      ε₀ * Cχ ≤ 1 / (2 * (Cχ + 1)) * Cχ := mul_le_mul_of_nonneg_right h1 hCχ.le
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith
  have hε₀N : 6 * (Cχ + 2) * ε₀ ≤ δN := by
    have h1 : ε₀ ≤ δN / (6 * (Cχ + 2)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  let t₀ := 1 / (8 * AE)
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have ht₀E : t₀ * AE = 1 / 8 := by dsimp [t₀]; field_simp
  refine ⟨ε₀, t₀, min (1 / 8) (δN / 3), hε₀, hε₀h, ht₀, by positivity, ?_⟩
  intro index D j w z μ hz hreg u hu
  set χu : ℂ := (D.shell.chi (D.A u) : ℂ)
  set L := linearDispersion D.shell w u
  set E := normalizedRescaledDispersionRemainder D.shell j w u
  have hL : ‖L‖ = momentumNorm (D.A u) := adaptedLinearDispersion_norm D w u
  have hzχ : ‖(z : ℂ) * χu‖ ≤ ε₀ * Cχ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hz (hχ index u) (abs_nonneg _) hε₀.le
  have ha : 1 / 2 ≤ ‖1 + (z : ℂ) * χu‖ := by
    have := norm_one_add_ge (x := (z : ℂ) * χu)
    linarith
  have hEu : ‖E‖ ≤ AE := hE index j w u hu
  rcases hreg with ⟨hμ0, hμt⟩ | ⟨Z, hZ, hμ⟩
  · -- small `μ`
    have hmain : 1 / 8 ≤ ‖criticalRescaledRunningDenominator D j w z μ u‖ := by
      have htri := norm_sub_le (criticalRescaledRunningDenominator D j w z μ u) ((μ : ℂ) * E)
      have hsub : criticalRescaledRunningDenominator D j w z μ u - (μ : ℂ) * E =
          (1 + (z : ℂ) * χu) * L := by
        simp only [criticalRescaledRunningDenominator, χu, L, E]; ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0] at htri
      have hprod : 1 / 4 ≤ ‖1 + (z : ℂ) * χu‖ * ‖L‖ := by
        rw [hL]
        calc
          (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
          _ ≤ ‖1 + (z : ℂ) * χu‖ * momentumNorm (D.A u) :=
            mul_le_mul ha hu.1 (by norm_num) (norm_nonneg _)
      have hμE : μ * ‖E‖ ≤ 1 / 8 := by
        calc
          μ * ‖E‖ ≤ t₀ * AE := mul_le_mul hμt hEu (norm_nonneg _) ht₀.le
          _ = 1 / 8 := ht₀E
      linarith
    exact (min_le_left _ _).trans hmain
  · -- `Z` close to one
    have hZlo : 1 / 2 ≤ Z := by
      have := (abs_le.mp hZ).1
      linarith
    have hZhi : Z ≤ 3 / 2 := by
      have := (abs_le.mp hZ).2
      linarith
    have hZpos : 0 < Z := by linarith
    have hZC : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZpos.ne'
    set N := adaptedNormalizedRescaledDispersion D j w u
    have hNid := adaptedNormalizedRescaledDispersion_eq_linear_add D j w u
    have hd : criticalRescaledRunningDenominator D j w z μ u =
        (Z : ℂ)⁻¹ * N + ((1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu) * L := by
      rw [show N = L + (infraredScale D.shell j : ℂ) * E from hNid]
      simp only [criticalRescaledRunningDenominator, hμ, Complex.ofReal_div, χu, L, E]
      field_simp
      ring
    have hNlow : δN ≤ ‖N‖ := hN index j w u hu
    have hZinv : 2 / 3 ≤ Z⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hZpos]
      linarith
    have hone : ‖(1 : ℂ) - (Z : ℂ)⁻¹‖ ≤ 2 * ε₀ := by
      have heq : (1 : ℂ) - (Z : ℂ)⁻¹ = (((Z - 1) / Z : ℝ) : ℂ) := by
        push_cast
        field_simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hZpos,
        div_le_iff₀ hZpos]
      nlinarith [abs_nonneg (Z - 1)]
    have hcoef : ‖(1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu‖ ≤ ε₀ * (Cχ + 2) := by
      calc
        ‖(1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu‖ ≤ ‖(1 : ℂ) - (Z : ℂ)⁻¹‖ + ‖(z : ℂ) * χu‖ :=
          norm_add_le _ _
        _ ≤ 2 * ε₀ + ε₀ * Cχ := add_le_add hone hzχ
        _ = ε₀ * (Cχ + 2) := by ring
    have hfirst : 2 / 3 * δN ≤ ‖(Z : ℂ)⁻¹ * N‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos]
      exact mul_le_mul hZinv hNlow hδN.le (by positivity)
    have hsecond : ‖((1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu) * L‖ ≤ ε₀ * (Cχ + 2) * 2 := by
      rw [norm_mul, hL]
      exact mul_le_mul hcoef hu.2 (momentumNorm_nonneg _) (by positivity)
    have htri := norm_sub_le ((Z : ℂ)⁻¹ * N + ((1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu) * L)
      (((1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu) * L)
    rw [add_sub_cancel_right] at htri
    rw [hd]
    have : δN / 3 ≤ ‖(Z : ℂ)⁻¹ * N + ((1 - (Z : ℂ)⁻¹) + (z : ℂ) * χu) * L‖ := by
      nlinarith
    exact (min_le_right _ _).trans this

/-- A common lower bound for the absorbed denominator, in both normalization
regimes, for the actual matched dispersions (§5.4.2 [`sec:critical-flow`]). -/
theorem lastMode_uniformMatchedRunningDenominator_lower
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε₀ t₀ d : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < t₀ ∧ 0 < d ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ j ν z μ, |z| ≤ ε₀ → CriticalRunningRegime M.infrared j ε₀ t₀ μ →
      ∀ u ∈ criticalRescaledAnnulus M.infrared,
        d ≤ ‖criticalRescaledRunningDenominator M.infrared j ν z μ u‖ := by
  obtain ⟨_, Cχ, _, hCχ, _, hχb⟩ := F.source.cutoffGevreyTwo
  have hχ (x : ℝ × ℝ) : |F.source.chart.chi x| ≤ Cχ := by
    simpa [norm_iteratedFDeriv_zero] using hχb 0 x
  let I := 2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  let r := 2 * max I 1
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (zero_le_one.trans (le_max_right _ _))
  obtain ⟨AE, _, hAE, _, hE⟩ := lastMode_uniformMatchedRemainderJets F r hr
  obtain ⟨δN, hδN, hN⟩ := lastMode_uniformMatchedNormalizedDispersion_lower F
  let ι := {x : Σ a : DressedSourceParameter F.s₀.1 F.bStar,
      Σ β δ : ℝ, Σ w : LiquidHoneycombWeights, Σ Dk : FourierTorus → ℂ,
      LastModeMatchedDispersion β w Dk δ //
      x.2.2.2.2.2.physical = F.physicalSetup x.1 ∧
        x.2.2.2.2.2.infrared.shell.chi = x.2.2.2.2.2.physical.chi}
  let charts (x : ι) := x.val.2.2.2.2.2.infrared
  have hcut (x : ι) (u : ℝ × ℝ) : |(charts x).shell.chi ((charts x).A u)| ≤ Cχ := by
    change |x.val.2.2.2.2.2.infrared.shell.chi _| ≤ _
    rw [x.property.2, x.property.1]
    exact hχ _
  have hrem (x : ι) (j : ℕ) (ν : Fin 2) (u : ℝ × ℝ)
      (hu : u ∈ criticalRescaledAnnulus (charts x)) :
      ‖normalizedRescaledDispersionRemainder (charts x).shell j ν u‖ ≤ AE := by
    let M := x.val.2.2.2.2.2
    have hInv : ‖M.infrared.A.symm.toContinuousLinearMap‖ ≤ I := by
      rw [lastMode_matchedAdaptedCoordinateEquiv_eq F x.val.1 M x.property.1]
      exact dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall x.val.1
    have hur : ‖u‖ ≤ r := (criticalRescaledAnnulus_norm_le _ hu).trans
      (mul_le_mul_of_nonneg_left (max_le_max_right 1 hInv) (by norm_num))
    simpa [charts, norm_iteratedFDeriv_zero] using hE x.val.1 M x.property.1 j ν u hur 0
  obtain ⟨ε₀, t₀, d, hε₀, hε₀h, ht₀, hd, hlow⟩ :=
    lastMode_runningDenominator_lower_of_chartBounds charts Cχ AE δN hCχ hAE hδN hcut hrem
      (fun x => hN x.val.1 x.val.2.2.2.2.2 x.property.1)
  exact ⟨ε₀, t₀, d, hε₀, hε₀h, ht₀, hd, fun a β δ w Dk M hP hχeq =>
    hlow ⟨⟨a, β, δ, w, Dk, M⟩, hP, hχeq⟩⟩

end TiltedIsing.Impl.Transfer
