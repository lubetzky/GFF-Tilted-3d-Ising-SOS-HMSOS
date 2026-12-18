-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowTunedMemberMatch
import all TiltedIsing.Impl.RG.CriticalFlowTunedMemberMatch
import all TiltedIsing.Impl.RG.CriticalFlowNativeTunedSelection
import TiltedIsing.Impl.RG.CriticalFlowTunedChart
import Mathlib.Tactic

/-! # The native prescribed-zero solve on the full coefficient parameter range -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Set Transfer Weak51
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal

local instance packetFiveNativeTunedOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Native part of the prescribed-zero tuning argument (Proposition 5.40 [`prop:fixed-zero-tuning`]).
One pressure member, one density chart, and common bounds serve every admitted
temperature above a single positive threshold. The coefficient parameter ranges
over `F.parameterRange`, independently of the compact set of target densities.
The returned causal history starts at the corrected endpoint of the selected
trial parameter on the C.3 chart. The proof uses the honeycomb-parity, free-liquid and GMT17 inputs. -/
theorem physicalPacketFive_nativeTunedMatch_on_parameterRange_of_externalInputs
    (F : TemperatureIndexedFamily (ℝ × ℝ))
    (B : Set OpenDensitySimplex) (hB : IsCompact B)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hBrouwer : BrouwerFixedPointInput) (hPrinted : GMT17Proposition10Input) :
    ∃ (W : CoefficientRgCompactLiquidWeightSet)
      (support : ℝ) (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b)
      (w : B × DressedSourceParameter s.val b → W.weights)
      (ε : ConditionalRGDegreeParameter) (a : {x : ℝ // 0 < x}) (Cd cd C₁ C β₀ : ℝ),
      0 < Cd ∧ 0 < cd ∧ 0 < C₁ ∧ 0 < C ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange) (τ : B) (sites : ℕ ≃ HexCoord),
        let hξβ := coefficientRgMemSliceParameterRange F hξ β
        let Q := Classical.choice (propFermionInputCoefficientSplitting (F.slice β) β hβ ξ hξβ)
        let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
        let d := coefficientRgMovingScale Cd cd β
        ∃ (y : DressedSourceParameter s.val b)
          (hw : firstBulkSourceMarkedNorm
            (movingFirstStepBulkKernel Q (P.K (w (τ, y))) P.packingSize
              (P.packing (w (τ, y))) sites y) a c 0 < ⊤),
          let i := w (τ, y)
          let setup := sourceFastSetup (P.fast i) y
          let O := P.O i y
          let D := physicalNativeShellChart (movingNativeChart O)
          let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hw)
          physicalChartParameterNorm y.val ≤ C₁ * d ∧
          (∀ k, D.shell.D k = physicalDressedDispersion setup k) ∧
          (∀ k ∈ momentumSquare, physicalDressedDispersion setup k = 0 ↔
            k = coefficientRgOrientedFermiMomentum τ.val ∨
              k = -coefficientRgOrientedFermiMomentum τ.val) ∧
          (∀ j : ℕ, j ≤ 3 → ∀ k ∈ momentumSquare,
            coefficientRgLiquidWeightRatioDistance i.val τ.val +
              CoefficientRgDressedDispersionC3Deviation setup τ.val j k ≤ C₁ * d) ∧
          ∃ (κ ρ : ℝ) (M : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ),
            M.FlowIsCausal ∧ V.PhysicalReal ∧ M.initialInteraction = V ∧
            M.UniformBounds C criticalHistoryExponent ∧ M.dBeta ≤ d := by
  classical
  let q : OpenDensitySimplex := ⟨fun _ => 1/3, fun _ => by norm_num,
    by norm_num [Fin.sum_univ_succ]⟩
  let B' := insert q B
  have hB' : IsCompact B' := hB.insert q
  let compactDensities : CompactSpace B' := isCompact_iff_compactSpace.mp hB'
  let nonemptyDensities : Nonempty B' := ⟨⟨q, mem_insert _ _⟩⟩
  let densityFirstCountable : FirstCountableTopology OpenDensitySimplex := by
    unfold OpenDensitySimplex
    infer_instance
  let densityRegular : RegularSpace OpenDensitySimplex := by
    unfold OpenDensitySimplex
    infer_instance
  let densityLocallyCompact : LocallyCompactSpace B' := inferInstance
  let extend (τ : B) : B' := ⟨τ.val, mem_insert_of_mem _ τ.property⟩
  obtain ⟨W, capTuning, hCapTuning, hGeometry⟩ :=
    physicalPacketFive_tunedGeometry_on_member B' hB'
  obtain ⟨support, rate, hSupport, hRate, hSelect⟩ :=
    physicalPacketFive_nativeMemberWithJointRows_of_externalInputs F W hexistence hparity
  -- This is the index set of the existing member-level solve.
  let allParameters : Family := ⟨F, F.parameterRange, fun _ hξ => hξ, none⟩
  obtain ⟨capMatch, degreeMatch, hCapMatch, hDegreeMatch, hMatch⟩ :=
    physicalPacketFive_tunedMatch_on_member_of_markedMass allParameters W support rate hSupport
      hRate hexistence hparity hBrouwer hPrinted
  let ε : ConditionalRGDegreeParameter := ⟨(degreeMatch+1)⁻¹, by positivity,
    inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hDegree : degreeMatch ≤ ε.val⁻¹ := by dsimp [ε]; rw [inv_inv]; linarith
  obtain ⟨s, b, P, hs, hb, hFast, hEnvelope, hRow, pressure, a, Cd, cd, ha, hCd, hcd, hMarked⟩ :=
    hSelect ε (min capTuning capMatch) (min 1 capTuning) (lt_min hCapTuning hCapMatch)
      (lt_min one_pos hCapTuning)
  obtain ⟨G, w, hG, hw, hGeometry⟩ :=
    hGeometry P (hs.trans (min_le_left ..)) (hb.trans (min_le_right ..))
  let Yp := DressedSourceParameter s.val b
  let p (t : B' × Yp) := physicalPlaneToComplex (coefficientRgOrientedFermiMomentum t.1.val)
  have hp : Continuous p := by
    have hc (r : Fin 3) : Continuous fun v : OpenDensitySimplex => v.val r := by
      unfold OpenDensitySimplex
      exact (continuous_apply r).comp continuous_subtype_val
    have hρ (r : Fin 3) : Continuous fun t : B' × Yp => t.1.val.val r :=
      (hc r).comp (continuous_subtype_val.comp continuous_fst)
    change Continuous fun t : B' × Yp =>
      (↑(Real.pi * (1 - t.1.val.val 0)) : ℂ) + ↑(-Real.pi * (1 - t.1.val.val 1)) * Complex.I
    exact (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub (hρ 0)))).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub (hρ 1)))).mul
        continuous_const)
  obtain ⟨hPoint, hMap, hProfile, hLin, hDisp, hCut⟩ :=
    physicalPacketFive_outerChart_continuous_on_weightCurve P w Prod.snd p hw
      (continuous_subtype_val.comp continuous_snd) hp
      (fun t => (hGeometry t.1 t.2).1) (fun t => (hGeometry t.1 t.2).2.1)
  obtain ⟨C, Y, hC, hY, hMatch⟩ :=
    hMatch P (hs.trans (min_le_right ..)) (hb.trans (min_le_left ..)) ε hDegree pressure a ha w hw
      hPoint hMap hProfile hLin hDisp hCut hFast hEnvelope hRow Cd cd hCd hcd
  let C₁ := max 1 G * Y
  have hC₁ : 0 < C₁ := mul_pos (zero_lt_one.trans_le (le_max_left ..)) hY
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp (hMarked.and hMatch)
  refine ⟨W, support, s, b, P, fun t => w (extend t.1, t.2),
    ε, a, Cd, cd, C₁, C, max 1 β₁, hCd, hcd, hC₁, hC,
    zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro β hβ₀ hβ ξ hξ τ sites hξβ Q c d
  obtain ⟨hMarkedβ, hMatchβ⟩ := hβ₁ β ((le_max_right ..).trans hβ₀)
  have hMark (t : B' × Yp) :
      firstBulkSourceMarkedNorm
        (movingFirstStepBulkKernel Q (P.K (w t)) P.packingSize (P.packing (w t)) sites t.2)
        a c 0 ≤ ENNReal.ofReal d :=
    hMarkedβ hβ ξ hξβ Q (w t) t.2 sites
  obtain ⟨y, hFinite, hy, hFlow⟩ := hMatchβ hβ ⟨ξ, hξ⟩ sites hMark (extend τ)
  let i := w (extend τ, y)
  have hd : 0 ≤ d := (mul_pos hCd (Real.exp_pos _)).le
  have hBudget : Y * d ≤ C₁ * d := by
    simpa only [C₁, mul_assoc] using
      (le_mul_of_one_le_left (mul_nonneg hY.le hd) (le_max_left 1 G))
  refine ⟨y, hFinite, hy.trans hBudget, (P.chart i y).2.2.1,
    (hGeometry (extend τ) y).2.2.2.1, ?_, hFlow⟩
  intro j hj k hk
  calc
    _ ≤ G * physicalChartParameterNorm y.val := (hGeometry (extend τ) y).2.2.2.2 j hj k hk
    _ ≤ G * (Y * d) := mul_le_mul_of_nonneg_left hy hG.le
    _ ≤ C₁ * d := by
      simpa only [C₁, mul_assoc] using
        mul_le_mul_of_nonneg_right (le_max_right 1 G) (mul_nonneg hY.le hd)

end TiltedIsing.Impl.RG.Packet3
