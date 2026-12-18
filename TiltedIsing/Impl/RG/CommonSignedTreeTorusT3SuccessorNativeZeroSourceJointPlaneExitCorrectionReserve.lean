-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceJointPlaneExitRateCappedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalLeftSitePressure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
import Mathlib.Tactic

/-! # The joint-member selector with the correction-shell cap -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Lozenge Transfer Weak51 PhysicalT3Successor Dimers
open scoped ENNReal Topology

/-- The reserve selector remains valid after intersecting its pre-member scale cap with the
support cap from `physicalVacuumFirstChange_pairingBudgets_of_supportBound`. This fixes the
correction-shell control before the member is chosen. -/
theorem physicalT3_nativeZeroSource_on_jointMember_with_uvReceiver_reserve_and_correctionShell
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (H : ℝ) (hH : 0 < H) (hShape : F.D.shapeConstant ≤ H)
    (capFor scaleFor degreeFor :
      {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :
    let capForCorr : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x} →
      {x : ℝ // 0 < x} := fun support lo floorRate =>
        let hCorr := physicalVacuumFirstChange_pairingBudgets_of_supportBound
          support.val support.property
        let capCorr := Classical.choose hCorr
        ⟨min (capFor support lo floorRate).val capCorr, by
          apply lt_min
          · exact (capFor support lo floorRate).property
          · rcases Classical.choose_spec hCorr with
              ⟨κ, Ci, Cg, Co, Cn, Gn, Cp, hcapCorr, -⟩
            exact hcapCorr⟩
    (∃ (support floorRate extBound pr lo c₁ cΓ : {x : ℝ // 0 < x}),
    ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support.val s b),
      s.val ≤ (capForCorr support lo floorRate).val ∧
      b ≤ (scaleFor support lo floorRate).val ∧
      b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁.val) ∧
      ∃ ε : ConditionalRGDegreeParameter,
        (degreeFor support lo floorRate).val ≤ ε.val⁻¹ ∧
        P.C.externalMass ≤ extBound.val ∧ s.val ≤ 1 ∧ b ≤ 1 ∧
        pr.val / 16 + 2 * ((2 * Real.sqrt (s.val / 2) * (4 * extBound.val)) * (4 * Real.exp 4)) +
          2 * (pr.val / 32) ≤ pr.val / 4 ∧
        (∀ (i : W.weights) (z : DressedSourceParameter s.val b) (T : RGTorusShape)
            (twist : Fin 3 → ℂ),
          uvExternalL1 T (P.cut i) twist *
            uvReceivingColumnConst c₁.val s.val (6 * b * s.val) (12 * b * s.val) ≤
              4 * extBound.val) ∧
        ∃ M κline Ci Cg : ℝ, 0 ≤ M ∧ 0 < κline ∧ 0 < Ci ∧ 0 < Cg ∧
          (∀ (i : W.weights) (z : DressedSourceParameter s.val b),
            VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) z) (P.O i z) M) ∧
          (∀ (i : W.weights) (z : DressedSourceParameter s.val b),
            Nonempty (JetKernelTreeShellControl
              (sourceRGShellPairing (P.O i z) (vacuumPlanarSectionDiagonal (P.O i z) 0))
              (min κline floorRate) s.val Ci Cg) ∧
            Summable (fun x : ℤ × ℤ =>
              firstIntegrationSpatialWeight
                (((min κline floorRate) / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2)) x *
                ‖dressedSourceFastSpatialMatrixElement (P.fast i) z x‖) ∧
            ‖(sourceFastSetup (P.fast i) z).y‖ ≤ s.val ∧
            4 * (Ci * 4 ^ jetMaxOrder) * s.val ≤ 1 / 2)) := by
  dsimp only
  exact physicalT3_nativeZeroSource_on_jointMember_with_uvReceiver_and_reserve_caps
    F hF W hexistence hparity hbulk H hH hShape
    (fun support lo floorRate =>
      let hCorr := physicalVacuumFirstChange_pairingBudgets_of_supportBound
        support.val support.property
      let capCorr := Classical.choose hCorr
      ⟨min (capFor support lo floorRate).val capCorr, by
        apply lt_min
        · exact (capFor support lo floorRate).property
        · rcases Classical.choose_spec hCorr with
            ⟨κ, Ci, Cg, Co, Cn, Gn, Cp, hcapCorr, -⟩
          exact hcapCorr⟩)
    scaleFor degreeFor

/-- The pressure certificate carried by a joint-member datum supplies the site chart,
determinant, and activity bounds. The producer returns `N₀`; use that value as the datum's
`Nseed` so every admitted torus is above the chart threshold. -/
theorem uvSectionS8SiteCaps_of_datumPressure
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (ε : ConditionalRGDegreeParameter)
    (pressure : VacuumPacketOneOuterPressure P ε) {Mbar B : ℝ}
    (hMbar : 0 ≤ Mbar) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ η = pressure.floor / 16 ∧
      ∀ᶠ β : ℝ in Filter.atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
          ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
            (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
            ∀ (w : LiquidHoneycombWeights), pressure.floor ≤ freeDimerPressure w →
            ∀ J : Finset (RGTorusEdgeOrbit T),
            ∃ chart : ∀ x : TorusFirstTreesInput T J, Bool →
                TorusFirstTreesInputChart (torusFirstTreesInputPattern x),
              ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                (∀ x tag, vacuumTorusEndpointSplitMass Q hT w y tag x ≠ 0 →
                  ‖((chart x tag).patchMatrix w y).det‖ ≠ 0) ∧
                ∀ M : ℝ, 0 ≤ M → M ≤ Mbar → ∀ z,
                  (∑' x : TorusFirstTreesInput T J,
                    if z ∈ torusFirstTreesInputSupport x ∧ x.isLeft then
                      ENNReal.ofReal (Real.exp ((pressure.floor / 4) *
                        vacuumTorusInputSize x)) *
                        ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x)
                    else 0) ≤ ENNReal.ofReal B := by
  have hσ : 0 ≤ pressure.floor / 4 := by positivity [pressure.positive]
  exact uvPrincipalLeftSite_chart_of_pressure F hexistence hparity pressure.positive
    hMbar hσ le_rfl hB

end TiltedIsing.Impl.RG.Packet3
