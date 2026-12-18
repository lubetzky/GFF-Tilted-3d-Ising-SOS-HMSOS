-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceTunedEndpoint
public import TiltedIsing.Impl.RG.CriticalFlowTunedGeometryExactChart
import TiltedIsing.Impl.RG.CriticalFlowTunedMemberMatch
import TiltedIsing.Impl.RG.CriticalFlowTunedChart
import all TiltedIsing.Impl.RG.CoefficientRgFixedZeroPhysicalChart
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Set Transfer Weak51
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Classical ENNReal Topology

local notation "Pos" => {x : ℝ // 0 < x}

local instance tunedCompactEndpointOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Choose the scale caps and tuning bound for a compact density set.
At each slope the matched endpoint can be tuned to every density in the
set, as needed for a winding chart on a density neighbourhood. -/
theorem s8TunedEndpoint_on_member_of_trialBounds_exactChart_allDensities
    (F : Family) (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (hQne : Q.Nonempty)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hB : BrouwerFixedPointInput) (hPrinted : GMT17Proposition10Input) :
    let W := fixedZeroExactChartWeightSet Q hQ
    let r := fixedZeroExactChartRadius Q hQ
    let ω := fixedZeroExactChartCurve Q hQ
    ∃ geometryCap : Pos,
      ∀ support rate : Pos, ∃ matchCap degree : Pos,
      ∀ (S : S8Selection F W), S.support = support → S.floorRate = rate →
      S.s.val ≤ min geometryCap.val matchCap.val → S.b ≤ geometryCap.val →
      degree.val ≤ S.ε.val⁻¹ → rate.val * Real.sqrt S.s.val ≤ S.A.val →
      (∃ A : ℝ, ∀ i y k, k ∈ momentumSquare →
        ‖movingFastCovarianceSymbol (sourceFastSetup (S.P.fast i) y) k‖ ≤ A) →
      (∃ envelope : HexCoord → ℝ, ∀ i, (S.P.K i).envelope = envelope) →
      (∃ row : HexCoord → ℝ, (∀ x, 0 ≤ row x) ∧
        Summable (fun x => firstIntegrationSpatialWeight S.P.C.externalExponent x * row x) ∧
        ∀ i y x, ‖(S.P.K i).externalKernel y x‖ ≤ row x) →
      S8TunedMarkedBudget S →
      ∃ Y : ℝ, S.Y ≤ Y ∧ ∀ hY : 0 ≤ Y,
        let S' : S8Selection F W := { S with Y := Y, yNonneg := hY }
        ∃ (w : Q × DressedSourceParameter S'.s.val S'.b → W.weights) (C B : ℝ),
          0 < C ∧ 0 < B ∧
          (∀ ρ y, ∃ z : Metric.closedBall (0 : ℂ) r,
            (z : ℂ) = (S'.s.val : ℂ) * y.val.1 ∧ w (ρ, y) = ω (ρ, z)) ∧
          ∀ᶠ β : ℝ in atTop,
            ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (sites : ℕ ≃ HexCoord) (density : Q),
              ∃ (y : DressedSourceParameter S'.s.val S'.b)
                (hm : S8MarkedAt hb ξ (w (density, y)) y sites),
                let i := w (density, y)
                ‖y.val‖ ≤ S'.Y * coefficientRgMovingScale S'.Cd S'.cd β ∧
                S8NativeMatchedAt hb ξ i y sites hm C criticalHistoryExponent ∧
                PhysicalPacketFiveTunedDispersionAt density.val i.val (sourceFastSetup (S'.P.fast i) y)
                  (B * coefficientRgMovingScale S'.Cd S'.cd β) := by
  let _ : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let _ : Nonempty Q := hQne.to_subtype
  let _ : FirstCountableTopology OpenDensitySimplex := by
    unfold OpenDensitySimplex
    infer_instance
  let _ : RegularSpace OpenDensitySimplex := by
    unfold OpenDensitySimplex
    infer_instance
  let W := fixedZeroExactChartWeightSet Q hQ
  obtain ⟨cap, hcap, hGeometry⟩ := physicalPacketFive_tunedGeometry_exactChart Q hQ
  refine ⟨⟨cap, hcap⟩, ?_⟩
  intro support rate
  obtain ⟨matchCap, degree, hMatchCap, hDegree, hSolve⟩ :=
    physicalPacketFive_tunedMatch_on_member_of_markedMass F W support.val rate.val
      support.property rate.property hL hP hB hPrinted
  refine ⟨⟨matchCap, hMatchCap⟩, ⟨degree, hDegree⟩, ?_⟩
  intro S hsupp hrate hs hb hdeg ha hFast hEnvelope hRow hMarked
  subst support
  subst rate
  obtain ⟨G, w, hG, hw, hCurve, hGeometry⟩ :=
    hGeometry S.P (hs.trans (min_le_left ..)) hb
  let p (t : Q × DressedSourceParameter S.s.val S.b) :=
    physicalPlaneToComplex (coefficientRgOrientedFermiMomentum t.1.val)
  have hp : Continuous p :=
    fixedZeroChart_target_continuous.comp (continuous_subtype_val.comp continuous_fst)
  obtain ⟨hPoint, hMap, hProfile, hLin, hDisp, hCut⟩ :=
    physicalPacketFive_outerChart_continuous_on_weightCurve S.P w Prod.snd p hw
      (continuous_subtype_val.comp continuous_snd) hp
      (fun t => (hGeometry t.1 t.2).1) (fun t => (hGeometry t.1 t.2).2.1)
  obtain ⟨C, Y, hC, hY, hSolve⟩ :=
    hSolve S.P (hs.trans (min_le_right ..)) S.star S.ε hdeg S.pressure S.A ha w hw
      hPoint hMap hProfile hLin hDisp hCut hFast hEnvelope hRow
      S.Cd.val S.cd.val S.Cd.property S.cd.property
  refine ⟨max S.Y Y, le_max_left .., fun hRadius =>
    ⟨w, C, G * Y, hC, mul_pos hG hY, hCurve, ?_⟩⟩
  filter_upwards [hSolve, hMarked] with β hSolve hMarked
  intro hb ξ sites density
  obtain ⟨y, hFinite, hy, hMatch⟩ :=
    hSolve hb ξ sites (fun v => hMarked hb ξ (w v) v.2 sites) density
  let i := w (density, y)
  have hδ : 0 ≤ coefficientRgMovingScale S.Cd S.cd β :=
    mul_nonneg S.Cd.property.le (Real.exp_nonneg _)
  refine ⟨y, hFinite, (physicalChartParameter_norm_le_chartNorm y.val).trans
    (hy.trans (mul_le_mul_of_nonneg_right (le_max_right S.Y Y) hδ)), hMatch, ?_⟩
  refine ⟨⟨S.P.O i y, (S.P.chart i y).2.2.1⟩, (hGeometry density y).2.2.2.1, ?_⟩
  intro j hj k hk
  exact ((hGeometry density y).2.2.2.2 j hj k hk).trans
    ((mul_le_mul_of_nonneg_left hy hG.le).trans_eq (mul_assoc G Y _).symm)

end TiltedIsing.Impl.RG.Packet3
