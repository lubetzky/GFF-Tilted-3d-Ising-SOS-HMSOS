-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularSummation
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalChartError
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularBalance
import Mathlib.Tactic

/-! # The summed regular ultraviolet error in the physical chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

/-- The regular signed error in the original physical chart at one temperature. -/
@[expose] def LastModeMovingPhysicalRegularChartBound
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (β : ℝ) (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (a cD C c : ℝ) : Prop :=
    ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori)
      (cut : TorusFirstStepCutoff), cut.profile = firstParametersProfile →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (hF : S.family = F) (member : ι),
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    D.weights = cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    C₁.scale = cut.cutoff.d.1 →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y r out →
    let Γ := torusFirstStepModePeriodLattice T
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ v, (rgTorusPatternSize (P v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (v : Fin (m + 1)) : RGPlanarPattern :=
      A.planarLift T hT (P.val v).val (P.val v).property
    let hInj {m : ℕ} (P : Regular m) (v : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val v)
    let torus {m : ℕ} (P : Regular m) :=
      gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
        (fun v => witnessOrdinaryCoef A β ξ hT cut.cutoff.weights y (P.val v).val •
          witnessPatternInput cut y r out (P.val v).val)
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    let bulk {m : ℕ} (P : Regular m) := lastMode_regularBulkFibreCoordinate
      Q L M (p P) (hInj P) y D member r out sites
    let torusCoeff U := ∑' m : ℕ, ∑' P : Regular m,
      (monomialBasis d).coord U (torus P) / ((m + 1).factorial : ℂ)
    let bulkCoeff U := ∑' m : ℕ, ∑' P : Regular m, bulk P U / ((m + 1).factorial : ℂ)
    let b j := (out j).2
    let v : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let scale j := if b j then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let balanced (U : Finset (Fin (2 * d))) :=
      (U.filter (fun j => b j = true)).card = (U.filter (fun j => b j = false)).card
    ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
      (κ ρ s : ℝ), 0 < ρ → 0 < s → 2 * ρ * Real.sqrt s ≤ r → κ * Real.sqrt s ≤ cD →
    let rows f := lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x
        (fun U => f U * ∏ i, scale (U.orderEmbOfFin rfl i))))
    let bulkBalanced U := if balanced U then bulkCoeff U else 0
    finiteVolumeJetRowNorm Γ (fun n α z =>
      finiteVolumeBBFAlternatingRow Γ τ (rows torusCoeff n) α z -
      finiteVolumeBBFAlternatingRow Γ τ (rows bulkBalanced n) α z) κ ρ s ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))

set_option backward.isDefEq.respectTransparency false in
/-- The regular error in the physical shell chart has a common temperature rate
over the moving families satisfying the shared fast bounds and pressure floor
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The numerical bounds are uniform in the recorded exterior cutoff. -/
theorem lastMode_movingUltraviolet_physicalRegularChartError_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
      ∀ (F : DressedDispersionSourceFastFamily), LastModeMovingFastBounds F a₀ C₀ Cfast →
      ∀ {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      pressure ≤ freeDimerPressure D.weights → C₁.scale ≤ Cf.scale →
      Cf.ordinaryMass = C₁.ordinaryMass → Cf.rowExponent = C₁.rowExponent →
      Cf.rowMass = C₁.rowMass → Cf.externalExponent = C₁.externalExponent →
      Cf.externalMass = C₁.externalMass →
      r * lastMode_ultravioletExteriorCost Cf * Real.sqrt Cf.scale ≤ pressure / 128 →
      firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * r) *
      Real.sqrt Cf.scale ≤ pressure / 32 →
      LastModeMovingPhysicalRegularChartBound A β F D sites r L (matching D.weights) a cD C c := by
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, herr⟩ :=
    lastMode_movingUltraviolet_regularSummedPhysicalError_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  refine ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, ?_⟩
  filter_upwards [herr] with β herr
  intro F hfast ι Cf D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost
  let M := matching D.weights
  intro hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ S hF member hbare hw hf hd hm d out htuple
    Γ x Regular p hInj torus decay bulk torusCoeff bulkCoeff b v nsite fourier rB rW scale
    balanced τ hτ κ ρ s hρ hs hradius hweight rows bulkBalanced
  have hbal (U : Finset (Fin (2 * d))) (hU : torusCoeff U ≠ 0) : balanced U := by
    by_contra hn
    apply hU
    have hzero (m : ℕ) (P : Regular m) : (monomialBasis d).coord U (torus P) = 0 := by
      by_contra h
      exact hn (lastMode_movingUltraviolet_tuple_colourBalanced S β ξ hT cut r out
        (fun v => (P.val v).val) U h)
    simp only [torusCoeff, hzero, zero_div, tsum_zero]
  let err U := torusCoeff U - bulkCoeff U
  have hchart := lastMode_movingUltravioletPhysicalChartError_le T y cut out torusCoeff bulkCoeff
    r κ ρ s cD hr hρ hs hradius hweight hbal τ hτ
  refine hchart.trans ?_
  let V := Fintype.card (HexCoord ⧸ Γ)
  let weight (U : Finset (Fin (2 * d))) :=
    if 2 ≤ U.card then Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γ x U)) else 0
  have hmass : (V : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ U, weight U * ‖err U‖) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay) := by
    have h := herr F hfast D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂
    subst F
    exact h S.member member hbare hw hf hd hm out htuple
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
  rw [hsum]
  exact (mul_le_mul_of_nonneg_left hmass bot_le).trans_eq
    (ENNReal.ofReal_mul (by positivity : 0 ≤ (s ^ 2)⁻¹)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The regular error in the physical shell chart has a common temperature rate
over the moving families satisfying the shared fast bounds and pressure floor
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_physicalRegularChartError_uniform_of_fastBounds
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    (hRegularCost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ pressure / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) *
      Real.sqrt C₁.scale ≤ pressure / 32) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
      ∀ (F : DressedDispersionSourceFastFamily), LastModeMovingFastBounds F a₀ C₀ Cfast →
      ∀ {ι : Type*} (D : FirstStepFamilyData ι C₁), pressure ≤ freeDimerPressure D.weights →
      LastModeMovingPhysicalRegularChartBound A β F D sites r L (matching D.weights) a cD C c := by
  obtain ⟨L, M, a, cD, C, c, ha, hcD, hC, hc, H⟩ :=
    lastMode_movingUltraviolet_physicalRegularChartError_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  exact ⟨L, M, a, cD, C, c, ha, hcD, hC, hc,
    H.mono fun _ H F hF _ D hpD =>
      H F hF D hpD le_rfl rfl rfl rfl rfl rfl hRegularCost hPlanarCost⟩

/-- Compare the regular ultraviolet coefficients and their embedded planar
reference in the positive physical Fourier chart. Only the balanced part
of the reference contributes. This is the regular part of the finite-size
bound at the original character (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_physicalRegularChartError_of_matchedMember
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    (hRegularCost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤
      freeDimerPressure D.weights / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) *
      Real.sqrt C₁.scale ≤ freeDimerPressure D.weights / 32) :
    ∃ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
      LastModeMovingPhysicalRegularChartBound A β F D sites r L M a cD C c := by
  obtain ⟨a₀, C₀, Cfast, hfast⟩ := lastMode_movingFastBounds F
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hbound⟩ :=
    lastMode_movingUltraviolet_physicalRegularChartError_uniform_of_fastBounds A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C₁
      a₀ C₀ Cfast hfast.exponent_pos hfast.column_pos sites r hr hRegularCost hPlanarCost
  exact ⟨L, matching D.weights, a, cD, C, c, ha, hcD, hC, hc,
    hbound.mono fun _ h => h F hfast D le_rfl⟩

end TiltedIsing.Impl.Transfer
