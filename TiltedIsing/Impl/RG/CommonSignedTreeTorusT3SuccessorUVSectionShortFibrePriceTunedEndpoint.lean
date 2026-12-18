-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Entry
public import TiltedIsing.Impl.RG.CriticalFlowTunedDeterminants
import TiltedIsing.Impl.RG.CriticalFlowTunedMemberMatch
import TiltedIsing.Impl.RG.CriticalFlowTunedGeometry
import TiltedIsing.Impl.RG.CriticalFlowTunedChart
import all TiltedIsing.Impl.RG.CoefficientRgFixedZeroPhysicalChart
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Set Transfer Weak51
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Classical ENNReal Topology

local notation "Pos" => {x : ℝ // 0 < x}

local instance tunedEndpointOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The zero-order marked bound on all trial weights and parameters of a member. -/
@[expose] def S8TunedMarkedBudget {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
    (i : W.weights) (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
    let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb ξ.val
      (coefficientRgSlopeMemSlice F.range ξ.property β))
    firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
      (S.P.packing i) sites y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β)

/-- The physical kernel match and prescribed-density dispersion at a common endpoint. -/
@[expose] def S8TunedEndpointCoverage {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) {Q : Set OpenDensitySimplex} (density : F.K → Q)
    (w : Q × DressedSourceParameter S.s.val S.b → W.weights) (C B Y : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (sites : ℕ ≃ HexCoord),
    ∃ (y : DressedSourceParameter S.s.val S.b) (hw : S8MarkedAt hb ξ (w (density ξ, y)) y sites),
      let i := w (density ξ, y)
      let δ := coefficientRgMovingScale S.Cd S.cd β
      ‖y.val‖ ≤ Y * δ ∧
        S8NativeMatchedAt hb ξ i y sites hw C criticalHistoryExponent ∧
        PhysicalPacketFiveTunedDispersionAt (density ξ).val i.val (sourceFastSetup (S.P.fast i) y) (B * δ)

/-- Fix the geometry cap on the compact density set and the solve caps at
each support and rate. On a member with these caps, carry the moving-weight
match and the dispersion readout at one point of the prescribed-zero curve. -/
theorem s8TunedEndpoint_on_member_of_trialBounds
    (F : Family) (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (hQne : Q.Nonempty)
    (density : F.K → Q)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hB : BrouwerFixedPointInput) (hPrinted : GMT17Proposition10Input) :
    ∃ (W : CoefficientRgCompactLiquidWeightSet) (geometryCap : Pos),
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
      ∃ (w : Q × DressedSourceParameter S.s.val S.b → W.weights) (C B Y : ℝ),
        0 < C ∧ 0 < B ∧ 0 < Y ∧ S8TunedEndpointCoverage S density w C B Y := by
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  letI : Nonempty Q := hQne.to_subtype
  letI : FirstCountableTopology OpenDensitySimplex := by
    unfold OpenDensitySimplex
    infer_instance
  letI : RegularSpace OpenDensitySimplex := by
    unfold OpenDensitySimplex
    infer_instance
  obtain ⟨W, cap, hcap, hGeometry⟩ := physicalPacketFive_tunedGeometry_on_member Q hQ
  refine ⟨W, ⟨cap, hcap⟩, ?_⟩
  intro support rate
  obtain ⟨matchCap, degree, hMatchCap, hDegree, hSolve⟩ :=
    physicalPacketFive_tunedMatch_on_member_of_markedMass F W support.val rate.val
      support.property rate.property hL hP hB hPrinted
  refine ⟨⟨matchCap, hMatchCap⟩, ⟨degree, hDegree⟩, ?_⟩
  intro S hsupp hrate hs hb hdeg ha hFast hEnvelope hRow hMarked
  subst support
  subst rate
  obtain ⟨G, w, hG, hw, hGeometry⟩ :=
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
  refine ⟨w, C, G * Y, Y, hC, mul_pos hG hY, hY, ?_⟩
  filter_upwards [hSolve, hMarked] with β hSolve hMarked
  intro hb ξ sites
  obtain ⟨y, hFinite, hy, hMatch⟩ :=
    hSolve hb ξ sites (fun v => hMarked hb ξ (w v) v.2 sites) (density ξ)
  let i := w (density ξ, y)
  refine ⟨y, hFinite, (physicalChartParameter_norm_le_chartNorm y.val).trans hy, hMatch, ?_⟩
  refine ⟨⟨S.P.O i y, (S.P.chart i y).2.2.1⟩, (hGeometry (density ξ) y).2.2.2.1, ?_⟩
  intro j hj k hk
  exact ((hGeometry (density ξ) y).2.2.2.2 j hj k hk).trans
    ((mul_le_mul_of_nonneg_left hy hG.le).trans_eq (mul_assoc G Y _).symm)

end TiltedIsing.Impl.RG.Packet3
