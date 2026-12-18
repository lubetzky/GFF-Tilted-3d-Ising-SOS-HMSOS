-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeUniformFamilyMass
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # Eventual family-level long-native carrier mass -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" => SProd.sprod (Filter.atTop : Filter ℕ)
  (Filter.atTop : Filter (Finset HexVertex))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The selection-dependent budget left after normalizing the half-scale chart prefactor,
the eventual activity denominator, and the weighted receiver leg. -/
@[expose] noncomputable def uvSectionS8LongNativeFamilyBudget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo) : ℝ :=
  let a := 8 * Real.sqrt 3 * S.H.val * S.κ.val
  let sc := S.s.val / 2
  let η := pressure.val / 16
  2 * sc⁻¹ ^ 2 * (4 * C.extBound)⁻¹ *
    Real.exp (a ^ 2 * sc / (2 * η)) * C.Bsite * C.legBound

/-- The family budget is nonnegative under the selected external and leg bounds. -/
theorem uvSectionS8LongNativeFamilyBudget_nonneg
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo) :
    0 ≤ uvSectionS8LongNativeFamilyBudget S pressure N lo hlo C := by
  dsimp [uvSectionS8LongNativeFamilyBudget]
  positivity [S.s.property, C.hExt, C.hBsite, C.hLegBound]

/-- The all-orders raw mass is eventually bounded uniformly over every receiver tuple and its
datum. The seed threshold may depend on temperature, as in the pressure-site selector; all
normalization constants are fixed after the S-8 selection and are absorbed into one budget. -/
theorem uvSectionS8AllOrdersCarrierMassAfterFloor_of_familyInputs
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo) :
    ∃ budget : ℝ≥0,
      (budget : ℝ) = uvSectionS8LongNativeFamilyBudget S pressure N lo hlo C ∧
      ∀ᶠ β : ℝ in Filter.atTop,
        ∀ hβ : β ∈ (F.D.slice β).betaRange,
          ∃ Nsite : ℕ, ∀ (Nseed : ℕ), max N Nsite ≤ Nseed →
            ∀ x : S8ReceiverTuple S Nseed β, ∀ t : Window,
              (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[(s8DatumOfTuple S x).T],
                ENNReal.ofReal
                  (finiteVolumeJetChartWeight Γ[(s8DatumOfTuple S x).T]
                    S.κ.val S.ρ (S.s.val / 2) j *
                    ‖uvSectionS8AllOrdersCarrierAt
                      (s8DatumOfTuple S x).toPhysicalDatum t k j‖)) ≤
                ENNReal.ofReal ((budget : ℝ) *
                  coefficientRgMovingScale S.Cd.val S.cd.val β *
                  Real.exp (-(((8 * Real.sqrt 3 * S.H.val * S.κ.val) /
                    (2 * Real.sqrt (24 * S.H.val))) *
                    Real.sqrt ((s8DatumOfTuple S x).T.scale * (S.s.val / 2))))) := by
  classical
  let a := 8 * Real.sqrt 3 * S.H.val * S.κ.val
  let sc := S.s.val / 2
  let η := pressure.val / 16
  let v := pressure.val / 32
  let Lfast := C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / sc)
  let E := Real.exp (a ^ 2 * sc / (2 * η))
  let D := 4 * ((32 * Real.exp 4 * Lfast) * (E * C.Bsite) / v)
  let budgetR := uvSectionS8LongNativeFamilyBudget S pressure N lo hlo C
  have hsc : 0 < sc := by dsimp [sc]; exact half_pos S.s.property
  have hη : 0 < η := by dsimp [η]; positivity [pressure.property]
  have hv : 0 < v := by dsimp [v]; positivity [pressure.property]
  have hδ : ∀ β : ℝ, 0 < coefficientRgMovingScale S.Cd.val S.cd.val β := by
    intro β
    unfold coefficientRgMovingScale
    exact mul_pos S.Cd.property (Real.exp_pos _)
  have hD : 0 ≤ D := by
    dsimp [D, E, Lfast]
    positivity [C.hMline, C.hCi, hsc, hv, hη, C.hBsite]
  have hsmall : ∀ᶠ β : ℝ in Filter.atTop,
      D * coefficientRgMovingScale S.Cd.val S.cd.val β ≤ 1 / 2 := by
    have hlimit : Tendsto (fun β : ℝ => D * coefficientRgMovingScale S.Cd.val S.cd.val β)
        atTop (𝓝 0) := by
      simpa only [coefficientRgMovingScale, mul_zero] using
        (firstBulkRate_tendsto_zero S.Cd.val S.cd.val S.cd.property).const_mul D
    filter_upwards [((tendsto_order.1 hlimit).2 _ (by norm_num : (0 : ℝ) < 1 / 2))]
      with β hβ
    exact le_of_lt hβ
  have hBudgetNonneg : 0 ≤ budgetR :=
    uvSectionS8LongNativeFamilyBudget_nonneg S pressure N lo hlo C
  have hBudgetPosPart : 0 ≤ (S.s.val / 2)⁻¹ ^ 2 * (4 * C.extBound)⁻¹ := by
    positivity [hsc, C.hExt]
  have hBudgetReal :
      budgetR = 2 * sc⁻¹ ^ 2 * (4 * C.extBound)⁻¹ * E * C.Bsite * C.legBound := by
    dsimp [budgetR, uvSectionS8LongNativeFamilyBudget, a, sc, η, E]
  refine ⟨⟨budgetR, hBudgetNonneg⟩, rfl, ?_⟩
  filter_upwards [C.memberCaps, hsmall] with β hCaps hsmallβ
  intro hβ
  rcases hCaps hβ with ⟨Nsite, hNsite⟩
  refine ⟨Nsite, ?_⟩
  intro Nseed hseed x t
  rcases hNsite Nseed hseed with ⟨hFloor, hAllCaps⟩
  rcases hAllCaps x with ⟨hSite, hStencil, hFastSample, hFastData, hExternal,
    hWeightedRate, hFastLineNorm, hLeg⟩
  let d := s8DatumOfTuple S x
  have hRaw := uvSectionS8AllOrdersRawChartMassAt_le_of_familyInputs
    S pressure N lo hlo C x hseed hFloor hSite hStencil hFastSample hFastData hExternal
      hWeightedRate hFastLineNorm hLeg t
  have hRadius : (d.T.scale : ℝ) / (24 * S.H.val) ≤ vacuumTreeSystole d.T / 4 :=
    vacuumTreeSystole_quarter_ge (F.D.slice β) d.hT
      ((F.D.shapeConstant_bound β d.hβ).trans S.shape)
  have hA : 0 ≤ a := by
    dsimp [a]
    positivity [S.H.property, S.κ.property]
  have hLfast : 0 ≤ Lfast := by
    dsimp [Lfast]
    positivity [C.hMline, C.hCi, hsc]
  have hXeq :
      4 * ((ENNReal.ofReal (32 * Real.exp 4 * Lfast) *
        (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
          coefficientRgMovingScale S.Cd.val S.cd.val β))) /
        ENNReal.ofReal v) = ENNReal.ofReal
          (D * coefficientRgMovingScale S.Cd.val S.cd.val β) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * Real.exp 4 * Lfast)]
    rw [← ENNReal.ofReal_div_of_pos hv]
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num]
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
    congr 1
    dsimp [D, E, Lfast]
    ring
  have hXle :
      4 * ((ENNReal.ofReal (32 * Real.exp 4 * Lfast) *
        (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
          coefficientRgMovingScale S.Cd.val S.cd.val β))) /
        ENNReal.ofReal v) ≤ ENNReal.ofReal (1 / 2) := by
    rw [hXeq]
    exact ENNReal.ofReal_le_ofReal (hsmallβ)
  have hDen : ENNReal.ofReal (1 / 2) ≤
      1 - 4 * ((ENNReal.ofReal (32 * Real.exp 4 * Lfast) *
        (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
          coefficientRgMovingScale S.Cd.val S.cd.val β))) /
        ENNReal.ofReal v) := by
    calc
      ENNReal.ofReal (1 / 2) = 1 - ENNReal.ofReal (1 / 2) := by
        calc
          _ = ENNReal.ofReal (1 - (1 / 2 : ℝ)) := by
            congr 1
            norm_num
          _ = ENNReal.ofReal 1 - ENNReal.ofReal (1 / 2) :=
            ENNReal.ofReal_sub 1 (q := (1 / 2 : ℝ)) (by norm_num)
          _ = _ := by simp
      _ ≤ _ := by
        have hXleOne :
            4 * ((ENNReal.ofReal (32 * Real.exp 4 * Lfast) *
              (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
                coefficientRgMovingScale S.Cd.val S.cd.val β))) /
              ENNReal.ofReal v) ≤ 1 := hXle.trans (by norm_num)
        exact (ENNReal.sub_le_sub_iff_left hXleOne (by simp)).2 hXle
  have hHalfInv : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hMark :
      ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
        coefficientRgMovingScale S.Cd.val S.cd.val β) =
        ENNReal.ofReal (E * C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    ring
  have hEBδ : 0 ≤ E * C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β := by
    dsimp [E]
    positivity [C.hBsite, hδ β]
  have hDiv :
      (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
        coefficientRgMovingScale S.Cd.val S.cd.val β)) /
        (1 - 4 * ((ENNReal.ofReal (32 * Real.exp 4 * Lfast) *
          (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
            coefficientRgMovingScale S.Cd.val S.cd.val β))) /
          ENNReal.ofReal v)) ≤
        2 * (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
          coefficientRgMovingScale S.Cd.val S.cd.val β)) := by
    calc
      _ ≤ (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
          coefficientRgMovingScale S.Cd.val S.cd.val β)) /
          ENNReal.ofReal (1 / 2) :=
        ENNReal.div_le_div_left hDen _
      _ = _ := by
        rw [div_eq_mul_inv, hHalfInv, inv_inv]
        ac_rfl
  have hDecBase :
      (a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)) ≥
        (a / 2) * Real.sqrt ((d.T.scale : ℝ) * sc / (24 * S.H.val)) := by
    have hmul := mul_le_mul_of_nonneg_left hRadius (le_of_lt hsc)
    have hrad : (d.T.scale : ℝ) * sc / (24 * S.H.val) ≤
        sc * (vacuumTreeSystole d.T / 4) := by
      convert hmul using 1; ring
    have hroot := Real.sqrt_le_sqrt hrad
    exact mul_le_mul_of_nonneg_left hroot (by positivity [hA])
  have hrootRewrite :
      (a / 2) * Real.sqrt ((d.T.scale : ℝ) * sc / (24 * S.H.val)) =
        (a / (2 * Real.sqrt (24 * S.H.val))) *
          Real.sqrt ((d.T.scale : ℝ) * sc) := by
    rw [Real.sqrt_div (by positivity : 0 ≤ (d.T.scale : ℝ) * sc) (24 * S.H.val)]
    have hsqrtPos : 0 < Real.sqrt (24 * S.H.val) :=
      Real.sqrt_pos.2 (by positivity [S.H.property])
    have hsqrt : Real.sqrt (24 * S.H.val) ≠ 0 := ne_of_gt hsqrtPos
    field_simp [hsqrt]
  have hDecay :
      Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4))) ≤
        Real.exp (-((a / (2 * Real.sqrt (24 * S.H.val))) *
          Real.sqrt ((d.T.scale : ℝ) * sc))) := by
    apply Real.exp_le_exp.mpr
    calc
      -(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)) =
          -((a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4))) := by ring
      _ ≤ -((a / 2) * Real.sqrt ((d.T.scale : ℝ) * sc / (24 * S.H.val))) :=
        neg_le_neg hDecBase
      _ = -((a / (2 * Real.sqrt (24 * S.H.val))) *
          Real.sqrt ((d.T.scale : ℝ) * sc)) := by rw [hrootRewrite]
  have hBoundENN :
      ENNReal.ofReal (sc⁻¹ ^ 2 * (4 * C.extBound)⁻¹ *
        Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) *
        (((ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
          coefficientRgMovingScale S.Cd.val S.cd.val β)) /
          (1 - 4 * ((ENNReal.ofReal (32 * Real.exp 4 * Lfast) *
            (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
              coefficientRgMovingScale S.Cd.val S.cd.val β))) /
            ENNReal.ofReal v))) * ENNReal.ofReal C.legBound) ≤
        ENNReal.ofReal (budgetR * coefficientRgMovingScale S.Cd.val S.cd.val β *
          Real.exp (-((a / (2 * Real.sqrt (24 * S.H.val))) *
            Real.sqrt ((d.T.scale : ℝ) * sc)))) := by
    have hFactor := mul_le_mul_of_nonneg_right hDiv (by simp : 0 ≤ ENNReal.ofReal C.legBound)
    have hPrefNonneg : 0 ≤ ENNReal.ofReal
        (sc⁻¹ ^ 2 * (4 * C.extBound)⁻¹ *
          Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) := by
      positivity
    have hInner :
        ENNReal.ofReal (sc⁻¹ ^ 2 * (4 * C.extBound)⁻¹ *
          Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) *
          (((ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
            coefficientRgMovingScale S.Cd.val S.cd.val β)) /
            (1 - 4 * ((ENNReal.ofReal (32 * Real.exp 4 * Lfast) *
              (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
                coefficientRgMovingScale S.Cd.val S.cd.val β))) /
              ENNReal.ofReal v))) * ENNReal.ofReal C.legBound) ≤
        ENNReal.ofReal (sc⁻¹ ^ 2 * (4 * C.extBound)⁻¹ *
          Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) *
          (2 * (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
            coefficientRgMovingScale S.Cd.val S.cd.val β)) * ENNReal.ofReal C.legBound) :=
      mul_le_mul_of_nonneg_left hFactor hPrefNonneg
    calc
      _ ≤ ENNReal.ofReal (sc⁻¹ ^ 2 * (4 * C.extBound)⁻¹ *
          Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) *
          (2 * (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
            coefficientRgMovingScale S.Cd.val S.cd.val β)) * ENNReal.ofReal C.legBound) := hInner
      _ ≤ ENNReal.ofReal (sc⁻¹ ^ 2 * (4 * C.extBound)⁻¹ *
          Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) *
          ENNReal.ofReal (2 * E * C.Bsite * coefficientRgMovingScale S.Cd.val
            S.cd.val β * C.legBound) := by
          gcongr
          rw [hMark]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
            ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hEBδ)]
          apply ENNReal.ofReal_le_ofReal
          exact le_of_eq (by ring)
      _ ≤ ENNReal.ofReal (sc⁻¹ ^ 2 * (4 * C.extBound)⁻¹ *
          Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) *
          ENNReal.ofReal (2 * E * C.Bsite * coefficientRgMovingScale S.Cd.val
            S.cd.val β * C.legBound) := by gcongr
      _ = ENNReal.ofReal (budgetR * coefficientRgMovingScale S.Cd.val S.cd.val β *
          Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hBudgetPosPart (Real.exp_nonneg _))]
          apply congrArg ENNReal.ofReal
          rw [hBudgetReal]
          rw [show sc = S.s.val / 2 by rfl]
          field_simp [ne_of_gt S.s.property, ne_of_gt C.hExt]
      _ ≤ ENNReal.ofReal (budgetR * coefficientRgMovingScale S.Cd.val S.cd.val β *
          Real.exp (-((a / (2 * Real.sqrt (24 * S.H.val))) *
            Real.sqrt ((d.T.scale : ℝ) * sc)))) := by
          apply ENNReal.ofReal_le_ofReal
          have hcoef : 0 ≤ budgetR * coefficientRgMovingScale S.Cd.val S.cd.val β :=
            mul_nonneg hBudgetNonneg (le_of_lt (hδ β))
          exact mul_le_mul_of_nonneg_left hDecay hcoef
  have hRawExpanded :
      uvSectionS8AllOrdersRawChartMassAt d.toPhysicalDatum t S.κ.val S.ρ sc ≤
        ENNReal.ofReal (sc⁻¹ ^ 2 * (4 * C.extBound)⁻¹ *
          Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) *
          (((ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
            coefficientRgMovingScale S.Cd.val S.cd.val β)) /
            (1 - 4 * ((ENNReal.ofReal (32 * Real.exp 4 * Lfast) *
              (ENNReal.ofReal E * ENNReal.ofReal (C.Bsite *
                coefficientRgMovingScale S.Cd.val S.cd.val β))) /
              ENNReal.ofReal v))) * ENNReal.ofReal C.legBound) := by
    simpa only [UVSectionLongNativeRawMassBound, d, a, sc, η, v, Lfast, E,
      coefficientRgMovingScale] using hRaw
  have hRawNorm := hRawExpanded.trans hBoundENN
  have hReindex := uvSectionS8AllOrdersRawChartMassAt_eq_consumerCarrierMass
    d.toPhysicalDatum t S.κ.val S.ρ sc (lt_of_lt_of_le (by norm_num) S.rho) hsc
  have hCarrierEq : ∀ k j,
      uvSectionS8AllOrdersCarrierAt d.toPhysicalDatum t k j =
        uvSectionS8AllOrdersConsumerCarrierAt d.toPhysicalDatum t k j :=
    fun k j => uvSectionS8AllOrdersCarrierAt_eq_consumerCarrierAt d.toPhysicalDatum t k j
  have hCarrierMass :
      (∑' k : ℕ, ∑' j : FiniteVolumeJetIndex Γ[d.toPhysicalDatum.T],
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ[d.toPhysicalDatum.T] S.κ.val S.ρ sc j *
          ‖uvSectionS8AllOrdersCarrierAt d.toPhysicalDatum t k j‖)) =
      uvSectionS8AllOrdersRawChartMassAt d.toPhysicalDatum t S.κ.val S.ρ sc := by
    rw [uvSectionS8AllOrdersRawChartMassAt_eq_consumerCarrierMass
      d.toPhysicalDatum t S.κ.val S.ρ sc
      (lt_of_lt_of_le (by norm_num) S.rho) hsc]
    apply tsum_congr
    intro k
    apply tsum_congr
    intro j
    rw [hCarrierEq]
  exact hCarrierMass.trans_le hRawNorm

end TiltedIsing.Impl.RG.Packet3
