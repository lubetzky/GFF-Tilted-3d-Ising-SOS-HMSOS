-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingMatchedSmoothQuadrature
import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedCompact
import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import TiltedIsing.Impl.RG.DressedDispersionSourceUniformGlobalGevrey
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-! # Common dispersion constants for the active last-mode charts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set Lozenge Dimers

private theorem lastMode_adaptedSupport_nearerCenter
    (D : AdaptedInfraredCutoffData) (j : ℕ) (ν : Fin 2) (q : ℝ × ℝ)
    (hχ : adaptedInfraredCutoff D j q ≠ 0) :
    min (dist (rgFourierProjection (D.shell.p ν + q)) (rgFourierProjection (D.shell.p 0)))
      (dist (rgFourierProjection (D.shell.p ν + q)) (rgFourierProjection (D.shell.p 1))) = ‖q‖ := by
  let p n := rgFourierProjection (D.shell.p n)
  let k := rgFourierProjection (D.shell.p ν + q)
  let R := 2 * ‖D.A.symm.toContinuousLinearMap‖ * D.shell.dStar.1
  have hq : ‖q‖ ≤ R := (le_of_not_gt fun h => hχ
    ((lastMode_adaptedCutoff_bounds D j q).2.2 h)).trans
      (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell j) (by positivity))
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

/-- The same positive lower bounds for the actual dressed and linear
symbols apply throughout the active charts of an exact-zero family.
The Taylor bound and the operator norm of the linear jet are also
uniform. These are dispersion inputs to the quadratic-normalization
estimate in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem lastMode_uniformActiveDispersion_bounds_of_chart
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ c A B : ℝ, 0 < c ∧ 0 < A ∧ 0 < B ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      (D : AdaptedInfraredCutoffData),
      D.A = dressedSourceAdaptedCoordinateEquiv F.toSmall a →
      D.shell.D = physicalDressedDispersion (F.physicalSetup a) →
      (D.shell.p 0 = physicalDispersionPlusCenter (F.physicalSetup a) ∧
        D.shell.p 1 = physicalDispersionMinusCenter (F.physicalSetup a)) →
      ∀ (ν : Fin 2) (q : ℝ × ℝ),
        c * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
        ‖D.shell.differential ν‖ ≤ B ∧
        ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ A ∧
        ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
          A * momentumNorm q^2 ∧
        (∀ j, adaptedInfraredCutoff D j q ≠ 0 →
          c * momentumNorm q ≤ ‖localDispersion D.shell ν q‖) := by
  obtain ⟨c₀, hc₀, hlower⟩ := rgDressedFourierDispersion_globalLower_uniform F
  obtain ⟨C, R, hC, hR, _, hjet⟩ := F.toSmall.physicalDressedDispersion_uniformGevreyTwo
  let I := 2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  let U := 2 * (dressedSourceChartControl F.source).matrixBound
  let c := min c₀ (I⁻¹) / Real.sqrt 2
  let A := C * R^2 * (Nat.factorial 2 : ℝ)^2
  let B := Real.sqrt 2 * U
  have hi : 0 < I :=
    mul_pos (by norm_num) (inv_pos.mpr (dressedSourceAdaptedLinearLowerConstant_pos F.toSmall))
  have hu : 0 < U :=
    mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos
  have hTwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hc : 0 < c := div_pos (lt_min hc₀ (inv_pos.mpr hi)) hTwo
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨c, A, B, hc, hA, mul_pos hTwo hu, ?_⟩
  intro a D hAeq hSymbol hCenter ν q
  have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := by
    change ‖D.A.symm.toContinuousLinearMap‖ ≤ I
    rw [hAeq]
    exact dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall a
  have hLin : ‖D.A.toContinuousLinearMap‖ ≤ U := by
    change ‖D.A.toContinuousLinearMap‖ ≤ U
    rw [hAeq]
    exact F.toSmall.adaptedCoordinateEquiv_norm_le a
  have hjet' (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 D.shell.D x‖ ≤ A := by
    change ‖iteratedFDeriv ℝ 2 D.shell.D x‖ ≤ A
    rw [hSymbol]
    exact hjet a 2 x
  refine ⟨?_, ?_, hjet' q, ?_, ?_⟩
  · rw [adaptedLinearDispersion_norm]
    have hqin : ‖q‖ ≤ I * momentumNorm (D.A q) := by
      calc
        ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
          D.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ _ := mul_le_mul hInv (momentumProductNorm_le _) (norm_nonneg _) hi.le
    have hmc : c * momentumNorm q ≤ I⁻¹ * ‖q‖ := by
      calc
        _ ≤ c * (Real.sqrt 2 * ‖q‖) :=
          mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm _) hc.le
        _ = min c₀ (I⁻¹) * ‖q‖ := by dsimp only [c]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    exact hmc.trans (by simpa only [inv_mul_cancel_left₀ hi.ne'] using
      mul_le_mul_of_nonneg_left hqin (inv_nonneg.mpr hi.le))
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hTwo.le hu.le)
    intro v
    change ‖linearDispersion D.shell ν v‖ ≤ B * ‖v‖
    rw [adaptedLinearDispersion_norm]
    calc
      _ ≤ Real.sqrt 2 * ‖D.A v‖ := momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ Real.sqrt 2 * (U * ‖v‖) := mul_le_mul_of_nonneg_left
        ((D.A.toContinuousLinearMap.le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hLin (norm_nonneg _))) hTwo.le
      _ = _ := by dsimp only [B]; ring
  · have ht := infrared_quadratic_taylor_bound D.shell.D_gevreyTwo.1 A hA.le hjet' (D.shell.p ν) q
    rw [D.shell.zero, sub_zero, (D.shell.hasDifferential ν).fderiv] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (momentumProductNorm_le _) 2) hA.le)
  · intro j hχ
    let k := rgFourierProjection (D.shell.p ν + q)
    have hz := hlower a k
    change c₀ * min (dist k (rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup a))))
      (dist k (rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup a)))) ≤ _ at hz
    rw [← hCenter.1, ← hCenter.2, lastMode_adaptedSupport_nearerCenter D j ν q hχ,
      rgDressedFourierDispersion_projection, ← hSymbol] at hz
    refine le_trans ?_ hz
    calc
      _ ≤ c * (Real.sqrt 2 * ‖q‖) :=
        mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm _) hc.le
      _ = min c₀ (I⁻¹) * ‖q‖ := by dsimp only [c]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)

/-- One ratio threshold and one denominator margin work for all
matchings in the fixed exact-zero family. This is the active-chart
denominator of the running logarithm in the proof of Proposition 5.37 [`prop:last-mode-source-formula`], with the
optional offset representing the current normalization increment. -/
theorem lastMode_uniformActiveDenominator_lower_of_smallHistory_of_chart
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 < c ∧
      ∀ (u : DressedSourceParameter F.s₀.1 F.bStar)
      (D : AdaptedInfraredCutoffData),
      D.A = dressedSourceAdaptedCoordinateEquiv F.toSmall u →
      D.shell.D = physicalDressedDispersion (F.physicalSetup u) →
      (D.shell.p 0 = physicalDispersionPlusCenter (F.physicalSetup u) ∧
        D.shell.p 1 = physicalDispersionMinusCenter (F.physicalSetup u)) →
      D.shell.dStar.1 = F.s₀.1 →
      (∀ ω, 4 * ε * ‖D.shell.differential ω‖ ≤ c) ∧
      ∀ (z Z : ℕ → ℝ), Z 0 = 1 →
      (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
      ∀ j, (∀ k ≤ j, |z k| ≤ ε) →
      ∀ (ω : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D j q ≠ 0 →
      ∀ a : ℝ, |a| ≤ ε →
        c * Z j * momentumNorm q ≤
          ‖(Z j : ℂ) * (1 + (a : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) *
            linearDispersion D.shell ω q +
            (localDispersion D.shell ω q - linearDispersion D.shell ω q)‖ := by
  obtain ⟨c, A, B, hc, hA, hB, hbounds⟩ := lastMode_uniformActiveDispersion_bounds_of_chart F
  let I := 2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  let K := 2 * Real.sqrt 2 * (I + 1)
  have hI : 0 < I := mul_pos (by norm_num)
    (inv_pos.mpr (dressedSourceAdaptedLinearLowerConstant_pos F.toSmall))
  have hTwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hK : 0 < K := by dsimp only [K]; positivity
  let e := min (1 / 4) (c / (16 * B))
  have he : 0 < e := by dsimp [e]; positivity
  have he₁ : e ≤ 1 / 4 := min_le_left _ _
  have he₂ : 16 * B * e ≤ c := by
    have h := min_le_right (1 / 4) (c / (16 * B))
    rw [le_div_iff₀ (by positivity)] at h
    simpa only [e, mul_comm (16 * B)] using h
  let t := c / (4 * A * K)
  have ht : 0 < t := by dsimp [t]; positivity
  have htEq : A * K * t = c / 4 := by dsimp [t]; field_simp
  obtain ⟨η, hη, -, hregime⟩ := criticalNormalization_regime F.s₀.property
    (show 0 < t / 2 by positivity) he
  refine ⟨min η e, c / 4, lt_min hη he, (min_le_right _ _).trans he₁, by positivity, ?_⟩
  intro u D hCoord hSymbol hCenter hDstar
  have hupper (ω : Fin 2) : ‖D.shell.differential ω‖ ≤ B := (hbounds u D hCoord hSymbol hCenter ω 0).2.1
  refine ⟨?_, ?_⟩
  · intro ω
    have hb := mul_le_mul (min_le_right η e) (hupper ω)
      (norm_nonneg _) he.le
    linarith
  intro z Z hZ₀ hstep j hz ω q hq hχ a ha
  obtain ⟨hZ, hreg⟩ := hregime z Z hZ₀ hstep j
    (fun k hk => (hz k hk).trans (min_le_left _ _))
  let s := infraredScale D.shell j
  let χ := adaptedInfraredCutoff D j q
  let L := linearDispersion D.shell ω q
  let d := localDispersion D.shell ω q
  let m := momentumNorm q
  have hm : 0 < m := (norm_pos_iff.mpr hq).trans_le (momentumProductNorm_le q)
  have hχbounds : 0 ≤ χ ∧ χ ≤ 1 := infraredCutoff_value_bounds _ _
  have hnorm : ‖q‖ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ * s :=
    le_of_not_gt fun h => hχ ((lastMode_adaptedCutoff_bounds D j q).2.2 h)
  have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := by
    rw [hCoord]
    exact dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall u
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨hL, _, _, hTaylor, hd⟩ := hbounds u D hCoord hSymbol hCenter ω q
  have hL' : ‖L‖ ≤ B * m :=
    ((D.shell.differential ω).le_opNorm q).trans (mul_le_mul (hupper ω)
      (momentumProductNorm_le q) (norm_nonneg _) hB.le)
  have haχ : ‖(a : ℂ) * (χ : ℂ)‖ ≤ e := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hχbounds.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hχbounds.2).trans (ha.trans (min_le_right _ _))
  let b := (Z j : ℂ) * (1 + (a : ℂ) * (χ : ℂ))
  let U := b * L + (d - L)
  change c / 4 * Z j * m ≤ ‖U‖
  rcases hreg with hclose | hsmall
  · have hZhi : Z j ≤ 2 := by linarith [(abs_le.mp hclose).2]
    have hb : ‖b - 1‖ ≤ 3 * e := by
      rw [show b - 1 = ((Z j : ℂ) - 1) + (Z j : ℂ) * ((a : ℂ) * (χ : ℂ)) by
        dsimp [b]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have haux := mul_le_mul hZhi haχ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hdiff : U - (b - 1) * L = d := by dsimp [U]; ring
    have htri := norm_sub_le U ((b - 1) * L)
    rw [hdiff, norm_mul] at htri
    have hdq := hd j hχ
    have hu := mul_le_mul hb hL' (norm_nonneg _) (show 0 ≤ 3 * e by positivity)
    have hbound : 3 * e * B ≤ c / 2 := by nlinarith
    have herror := mul_le_mul_of_nonneg_right hbound hm.le
    have hfirst := mul_le_mul_of_nonneg_right hZhi
      (show 0 ≤ c / 4 * m by positivity)
    nlinarith only [htri, hdq, hu, herror, hfirst]
  · have hms : m ≤ K * s := by
      calc
        m ≤ Real.sqrt 2 * ‖q‖ := momentumNorm_le_sqrt_two_mul_productNorm q
        _ ≤ Real.sqrt 2 * (2 * ‖D.A.symm.toContinuousLinearMap‖ * s) :=
          mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt 2 * (2 * I * s) := by gcongr
        _ ≤ K * s := by dsimp only [K]; nlinarith only [mul_nonneg hTwo.le hs.le]
    have hsZ : s ≤ t * Z j := by
      simpa only [s, infraredScale, hDstar, pow_succ, div_mul_eq_div_div, div_le_div_iff_of_pos_right
        (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div] using hsmall
    have hb : Z j / 2 ≤ ‖b‖ := by
      have he' := norm_sub_le (1 + (a : ℂ) * (χ : ℂ)) ((a : ℂ) * (χ : ℂ))
      rw [add_sub_cancel_right, norm_one] at he'
      rw [show ‖b‖ = Z j * ‖1 + (a : ℂ) * (χ : ℂ)‖ by
        simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]]
      have hh := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤
        ‖1 + (a : ℂ) * (χ : ℂ)‖) hZ.le
      linarith
    have hrem : ‖d - L‖ ≤ (c / 4 * Z j) * m := by
      have hmZ : m ≤ K * (t * Z j) := hms.trans (mul_le_mul_of_nonneg_left hsZ hK.le)
      calc
        _ ≤ A * m ^ 2 := hTaylor
        _ ≤ A * (K * (t * Z j)) * m := by
          rw [pow_two, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmZ hA.le) hm.le
        _ = _ := by rw [← htEq]; ring
    have hdiff : U - (d - L) = b * L := by dsimp [U]; ring
    have htri := norm_sub_le U (d - L)
    rw [hdiff, norm_mul] at htri
    have hlo := mul_le_mul hb hL (by positivity : 0 ≤ c * m) (norm_nonneg b)
    linarith only [htri, hrem, hlo]
 
/-- Dispersion estimates on the matched member's physical chart. -/
theorem lastMode_uniformActiveDispersion_bounds
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ c A B : ℝ, 0 < c ∧ 0 < A ∧ 0 < B ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ (ν : Fin 2) (q : ℝ × ℝ),
        c * momentumNorm q ≤ ‖linearDispersion M.infrared.shell ν q‖ ∧
        ‖M.infrared.shell.differential ν‖ ≤ B ∧
        ‖iteratedFDeriv ℝ 2 M.infrared.shell.D q‖ ≤ A ∧
        ‖localDispersion M.infrared.shell ν q - linearDispersion M.infrared.shell ν q‖ ≤
          A * momentumNorm q^2 ∧
        (∀ j, adaptedInfraredCutoff M.infrared j q ≠ 0 →
          c * momentumNorm q ≤ ‖localDispersion M.infrared.shell ν q‖) := by
  obtain ⟨c, A, B, hc, hA, hB, h⟩ := lastMode_uniformActiveDispersion_bounds_of_chart F
  refine ⟨c, A, B, hc, hA, hB, ?_⟩
  intro a β δ w Dk M hP
  exact h a M.infrared (lastMode_matchedAdaptedCoordinateEquiv_eq F a M hP)
    (M.infrared_symbol_eq.trans (congrArg physicalDressedDispersion hP))
    ⟨M.center_eq.1.trans (M.plus_eq.trans (congrArg physicalDispersionPlusCenter hP)),
      M.center_eq.2.trans (M.minus_eq.trans (congrArg physicalDispersionMinusCenter hP))⟩

/-- Denominator estimates on the matched member's physical chart. -/
theorem lastMode_uniformActiveDenominator_lower_of_smallHistory
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 < c ∧
      ∀ (u : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup u →
      let D := M.infrared
      (∀ ω, 4 * ε * ‖D.shell.differential ω‖ ≤ c) ∧
      ∀ (z Z : ℕ → ℝ), Z 0 = 1 →
      (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
      ∀ j, (∀ k ≤ j, |z k| ≤ ε) →
      ∀ (ω : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D j q ≠ 0 →
      ∀ a : ℝ, |a| ≤ ε →
        c * Z j * momentumNorm q ≤
          ‖(Z j : ℂ) * (1 + (a : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) *
            linearDispersion D.shell ω q +
            (localDispersion D.shell ω q - linearDispersion D.shell ω q)‖ := by
  obtain ⟨ε, c, hε, hε₁, hc, h⟩ := lastMode_uniformActiveDenominator_lower_of_smallHistory_of_chart F
  refine ⟨ε, c, hε, hε₁, hc, ?_⟩
  intro u β δ w Dk M hP
  apply h u M.infrared (lastMode_matchedAdaptedCoordinateEquiv_eq F u M hP)
    (M.infrared_symbol_eq.trans (congrArg physicalDressedDispersion hP))
    ⟨M.center_eq.1.trans (M.plus_eq.trans (congrArg physicalDispersionPlusCenter hP)),
      M.center_eq.2.trans (M.minus_eq.trans (congrArg physicalDispersionMinusCenter hP))⟩
  have hs := M.outer_scale_eq.trans (congrArg (fun P : PhysicalDispersionSetup => P.s0.1) hP)
  change M.infrared.shell.dStar.1 = (F.physicalSetup u).s0.1
  simpa only [infraredScale, pow_zero, div_one] using hs

end TiltedIsing.Impl.Transfer
