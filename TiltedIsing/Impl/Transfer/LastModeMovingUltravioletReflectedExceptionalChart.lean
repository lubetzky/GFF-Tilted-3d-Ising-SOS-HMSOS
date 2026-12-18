-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTorusRegularError
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartError

/-! # The exceptional ultraviolet error in the reflected shell chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- In the reflected shell chart, the exceptional torus tuples contribute
an exponentially small error. The representative radius and the diameter
reserve absorb the engineering weights of the chart norm (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_reflectedExceptionalChartError_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (r : ℝ) (hr : 0 < r) :
    ∃ dmax > 0, ∀ (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = w → cut.profile = firstParametersProfile →
      cut.cutoff.d.1 ≤ dmax → ∀ (F : DressedDispersionSourceFastFamily),
    ∃ (B b η s : ℝ), 0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < s ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (S : LastModeMovingCoordinates T y), S.family = F →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut r out
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X P := witnessOrdinaryCoef D β ξ hT w y P • witnessPatternInput cut y r out P
    let regular (U : Finset (Fin (2 * d))) :=
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)},
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) /
          ((m + 1).factorial : ℂ)
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable D β ξ hT S.family S.member cut y r out →
    ∀ (τ : Fin 2 → AddChar HexCoord ℂ), (∀ w x, ‖τ w x‖ = 1) →
      ∀ (κ ρ scale : ℝ), 0 < ρ → 0 < scale →
        2 * ρ * Real.sqrt scale ≤ r → κ * Real.sqrt scale ≤ s / 2 →
    let Λ := torusFirstStepModePeriodLattice T
    let colours j := !(out j).2
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let signed (U : Finset (Fin (2 * d))) :=
      ∏ j ∈ U, if colours j then (1 : ℂ) else -torusFirstStepModeGauge y
    let scaled (f : Finset (Fin (2 * d)) → ℂ) U :=
      signed U * ((r : ℂ)⁻¹ ^ U.card * f U)
    let rows f := lastModeUltravioletRelativeRows Λ τ
      (lastModeUltravioletMeanRows Λ (lastMode_ultravioletGroupedSiteRows colours x (scaled f)))
    let actual U := (monomialBasis d).coord U (∑' k, log k)
    finiteVolumeJetRowNorm Λ (fun n α z =>
      finiteVolumeBBFAlternatingRow Λ τ (rows actual n) α z -
      finiteVolumeBBFAlternatingRow Λ τ (rows regular n) α z) κ ρ scale ≤
      ENNReal.ofReal ((scale ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ))))) := by
  obtain ⟨dmax, hdmax, _, hbound⟩ :=
    lastMode_movingTorusRegularError_of_externalInputs D hexistence hparity w r hr.le
  refine ⟨dmax, hdmax, ?_⟩
  intro cut hw hprofile hcut F
  obtain ⟨B, b, η, s, hB, hb, hη, hs, hbound⟩ := hbound cut hw hprofile hcut F
  refine ⟨B, b, η, s, hB, hb, hη, hs, ?_⟩
  filter_upwards [hbound] with β hbound
  intro hβ
  obtain ⟨N, hbound⟩ := hbound hβ
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hN y hy₀ hy₁ hy₂ S hSF hbare d out a log G X regular hlog htuple
    τ hτ κ ρ scale hρ hscale hradius hweight Λ colours x signed scaled rows actual
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hsign (U : Finset (Fin (2 * d))) : ‖signed U‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro j _
    cases colours j <;> simp [hg]
  let weight (U : Finset (Fin (2 * d))) := Real.exp ((s / 2) *
      Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
        (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
  let err U := actual U - regular U
  have hscaled U (_ : 2 ≤ U.card) :
      ‖scaled actual U - scaled regular U‖ ≤ |r|⁻¹ ^ U.card * ‖err U‖ := by
    simp only [scaled, ← mul_sub, norm_mul, hsign, one_mul, norm_pow, norm_inv, Complex.norm_real, err]
    rfl
  refine (lastMode_ultravioletAlternatingChartError_le_supportMass Λ τ hτ colours x
    (scaled actual) (scaled regular) err r κ ρ scale (s / 2) hr hρ hscale hradius hweight hscaled).trans ?_
  let V := Fintype.card (HexCoord ⧸ Λ)
  let mass := ∑ U, if 2 ≤ U.card then ENNReal.ofReal (weight U * ‖err U‖) else 0
  have hVL : V = Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) :=
    (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hmass : (V : ℝ≥0∞)⁻¹ * mass ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ)))) := by
    rw [hVL]
    exact hbound ξ hξ T hT hN y hy₀ hy₁ hy₂ S hSF hbare out hlog htuple
  change ENNReal.ofReal ((V : ℝ)⁻¹) * ENNReal.ofReal ((scale ^ 2)⁻¹) * mass ≤ _
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast
    (Fintype.card_pos : 0 < Fintype.card (HexCoord ⧸ Λ))), ENNReal.ofReal_natCast]
  calc
    _ = ENNReal.ofReal ((scale ^ 2)⁻¹) * ((V : ℝ≥0∞)⁻¹ * mass) := by ac_rfl
    _ ≤ ENNReal.ofReal ((scale ^ 2)⁻¹) *
        ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
          Real.exp (-(2 * η * a * (T.scale : ℝ)))) :=
      mul_le_mul_of_nonneg_left hmass bot_le
    _ = _ := (ENNReal.ofReal_mul (by positivity : 0 ≤ (scale ^ 2)⁻¹)).symm

end TiltedIsing.Impl.Transfer
