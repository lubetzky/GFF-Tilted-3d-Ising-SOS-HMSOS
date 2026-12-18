-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularSummation
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartError
import Mathlib.Tactic

/-! # The summed regular ultraviolet error in the reflected, signed chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- The regular parts of the actual moving ultraviolet logarithm and of
the signed planar bulk fibre have exponentially close alternating charts.
The two supports use the reversed physical output colours and the
representative radius is removed in both readouts. This is the regular
part of the finite-size estimate before the bare matching shell
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_reflectedRegularChartError_of_matchedMember
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (sites : ℕ ≃ HexCoord) (rmax : ℝ) (hrmax : 0 < rmax) :
    ∃ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (r a cD C c : ℝ),
      0 < r ∧ r ≤ rmax ∧
        firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) * Real.sqrt C₁.scale ≤
          freeDimerPressure D.weights / 32 ∧
        0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori)
      (cut : TorusFirstStepCutoff), cut.profile = firstParametersProfile →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
      (member : ι),
    (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    D.weights = cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x) →
    C₁.scale = cut.cutoff.d.1 →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    WitnessMovingOrdinaryTupleSummable A β ξ hT F z cut y r out →
    let Γ := torusFirstStepModePeriodLattice T
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ v, (rgTorusPatternSize (P v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (v : Fin (m + 1)) : RGPlanarPattern :=
      A.planarLift T hT (P.val v).val (P.val v).property
    let hInj {m : ℕ} (P : Regular m) (v : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val v)
    let torus {m : ℕ} (P : Regular m) :=
      gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
        (fun v => witnessOrdinaryCoef A β ξ hT cut.cutoff.weights y (P.val v).val •
          witnessPatternInput cut y r out (P.val v).val)
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    let bulk {m : ℕ} (P : Regular m) := lastMode_regularBulkFibreCoordinate
      Q L M (p P) (hInj P) y D member r out sites
    let torusCoeff U := ∑' m : ℕ, ∑' P : Regular m,
      (monomialBasis d).coord U (torus P) / ((m + 1).factorial : ℂ)
    let bulkCoeff U := ∑' m : ℕ, ∑' P : Regular m, bulk P U / ((m + 1).factorial : ℂ)
    let colours j := !(out j).2
    let signed (U : Finset (Fin (2 * d))) :=
      ∏ j ∈ U, if colours j then (1 : ℂ) else -torusFirstStepModeGauge y
    let scale (f : Finset (Fin (2 * d)) → ℂ) U :=
      signed U * ((r : ℂ)⁻¹ ^ U.card * f U)
    ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
      (κ ρ s : ℝ), 0 < ρ → 0 < s → 2 * ρ * Real.sqrt s ≤ r → κ * Real.sqrt s ≤ cD →
    let rows f := lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows colours x (scale f)))
    finiteVolumeJetRowNorm Γ (fun n α z =>
      finiteVolumeBBFAlternatingRow Γ τ (rows torusCoeff n) α z -
      finiteVolumeBBFAlternatingRow Γ τ (rows bulkCoeff n) α z) κ ρ s ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay)) := by
  obtain ⟨r, hr, hrle, hRegularCost, hPlanarCost⟩ :=
    lastMode_exists_commonUltravioletRadius C₁ (freeDimerPressure D.weights) rmax
      (fatPatternPositivePressure D.weights).2 hrmax
  obtain ⟨L, M, a, cD, C, c, ha, hcD, hC, hc, herr⟩ :=
    lastMode_movingUltraviolet_regularSummedPhysicalError_of_matchedMember
      A hexistence hparity F D sites r hr hRegularCost hPlanarCost
  refine ⟨L, M, r, a, cD, C, c, hr, hrle, hPlanarCost, ha, hcD, hC, hc, ?_⟩
  filter_upwards [herr] with β herr
  intro hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm d out htuple
    Γ x Regular p hInj torus decay bulk torusCoeff bulkCoeff colours signed scale
    τ hτ κ ρ s hρ hs hradius hweight rows
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hsign (U : Finset (Fin (2 * d))) : ‖signed U‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro j _
    cases colours j <;> simp [hg]
  let err U := torusCoeff U - bulkCoeff U
  have hscale U (_ : 2 ≤ U.card) :
      ‖scale torusCoeff U - scale bulkCoeff U‖ ≤ |r|⁻¹ ^ U.card * ‖err U‖ := by
    simp only [scale, ← mul_sub, norm_mul, hsign, one_mul, norm_pow, norm_inv, Complex.norm_real, err]
    rfl
  have hchart := lastMode_ultravioletAlternatingChartError_le_supportMass Γ τ hτ colours x
    (scale torusCoeff) (scale bulkCoeff) err r κ ρ s cD hr hρ hs hradius hweight hscale
  refine hchart.trans ?_
  let V := Fintype.card (HexCoord ⧸ Γ)
  let weight (U : Finset (Fin (2 * d))) :=
    if 2 ≤ U.card then Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γ x U)) else 0
  have hmass : (V : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ U, weight U * ‖err U‖) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay) :=
    herr hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm out htuple
  have hsum : (∑ U, if 2 ≤ U.card then
      ENNReal.ofReal (Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γ x U)) * ‖err U‖)
      else 0) = ENNReal.ofReal (∑ U, weight U * ‖err U‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg (by
      intro U _
      apply mul_nonneg _ (norm_nonneg _)
      unfold weight
      split_ifs <;> positivity)]
    apply Finset.sum_congr rfl
    intro U _
    by_cases h : 2 ≤ U.card <;> simp [weight, h]
  change ENNReal.ofReal ((V : ℝ)⁻¹) * ENNReal.ofReal ((s ^ 2)⁻¹) * _ ≤ _
  rw [hsum, ENNReal.ofReal_inv_of_pos (by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty (HexCoord ⧸ Γ)) :
      0 < Fintype.card (HexCoord ⧸ Γ))), ENNReal.ofReal_natCast]
  calc
    _ = ENNReal.ofReal ((s ^ 2)⁻¹) *
        ((V : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ U, weight U * ‖err U‖)) := by ac_rfl
    _ ≤ ENNReal.ofReal ((s ^ 2)⁻¹) *
        ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay) :=
      mul_le_mul_of_nonneg_left hmass bot_le
    _ = _ := (ENNReal.ofReal_mul (by positivity : 0 ≤ (s ^ 2)⁻¹)).symm

end TiltedIsing.Impl.Transfer
