-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorNativeZeroSourceJointPlaneExitCorrectionReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeMarkovInputs
public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
public import TiltedIsing.Impl.RG.DefsAdmissible
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartCorrection
public import TiltedIsing.Impl.RG.TorusFirstStepSiteMode
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.External.HoneycombTorusParitySign
import Mathlib.Tactic

/-! # Site and receiver caps on the selected S-8 datum -/

public section

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
  TiltedIsing.Impl.Dimers
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

attribute [local instance] Classical.propDecidable

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The selected datum's own pressure certificate supplies the site chart, determinant, and
activity bounds. The returned seed is at least both the datum seed and the site's threshold. -/
theorem uvSectionS8JointMemberDatum_siteCaps_of_pressure
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    (F : Family) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    {Mbar B : ℝ} (hMbar : 0 ≤ Mbar) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ η = d.pressure.floor / 16 ∧
      ∀ᶠ β' : ℝ in Filter.atTop, let D := F.D.slice β'
        ∀ hβ' : β' ∈ D.betaRange, ∃ Nsite : ℕ, Nseed ≤ Nsite ∧
          ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange)
            (Q : RGCoefficientSplitCertificate D β' hβ' ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
            (J : Finset (RGTorusEdgeOrbit T)),
            Nsite ≤ T.scale → d.pressure.floor ≤ freeDimerPressure w →
            ∃ chart : ∀ x : TorusFirstTreesInput T J, Bool →
                TorusFirstTreesInputChart (torusFirstTreesInputPattern x),
              ∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                (∀ x tag, vacuumTorusEndpointSplitMass Q hT w y tag x ≠ 0 →
                  ‖((chart x tag).patchMatrix w y).det‖ ≠ 0) ∧
                ∀ M : ℝ, 0 ≤ M → M ≤ Mbar → ∀ z,
                  (∑' x : TorusFirstTreesInput T J,
                    if z ∈ torusFirstTreesInputSupport x ∧ x.isLeft then
                      ENNReal.ofReal (Real.exp ((d.pressure.floor / 4) *
                        vacuumTorusInputSize x)) *
                        ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x)
                    else 0) ≤ ENNReal.ofReal B := by
  obtain ⟨η, hη, hηeq, hSite⟩ :=
    uvSectionS8SiteCaps_of_datumPressure F.D hexistence hparity P d.ε d.pressure hMbar hB
  refine ⟨η, hη, ?_, ?_⟩
  · simpa using hηeq
  · classical
    filter_upwards [hSite] with β' hβ'
    intro D hD
    obtain ⟨N₀, hN₀⟩ := hβ' hD
    refine ⟨max Nseed N₀, le_max_left .., ?_⟩
    intro ξ hξ Q T hT w J hScale hw
    have hN₀Scale : N₀ ≤ T.scale := (le_max_right ..).trans hScale
    obtain ⟨chart, hForY⟩ := hN₀ ξ hξ Q hT hN₀Scale w hw J
    exact ⟨chart, fun y hy₀ hy₁ hy₂ => hForY y hy₀ hy₁ hy₂⟩

/-- The correction-shell producer applies to a joint datum when its scale lies below the same
pre-member support cap used by the correction-shell selector. -/
theorem uvSectionS8JointMemberDatum_correctionShell_of_selectedCap
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    (F : Family)
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (hCorrectionCap : s.val ≤ Classical.choose
      (physicalVacuumFirstChange_pairingBudgets_of_supportBound support d.hSupport)) :
    ∃ κ Ci Cg : ℝ, 0 < κ ∧ 0 < Ci ∧ 0 < Cg ∧
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
        κ (infraredScale (P.O d.i d.y).shell 0) Ci Cg) := by
  classical
  let hCorr := physicalVacuumFirstChange_pairingBudgets_of_supportBound support d.hSupport
  let capCorr := Classical.choose hCorr
  obtain ⟨κ, Ci, Cg, Co, Cn, Gn, Cp, hcapPos, hκ, hCi, hCg, hCo, hCn, hGn, hCp, hOuter⟩ :=
    Classical.choose_spec hCorr
  have hChart : (P.fast d.i).source.chart = kasteleynFamilyChart (P.K d.i).weights := by
    simpa only [P.weight_eq d.i] using
      (show (P.fast d.i).source.chart = kasteleynFamilyChart d.i.val from rfl)
  have hSupport : firstStepFamilyMovingSupportConstant (P.fast d.i).source ≤ support := by
    change firstStepFamilyMovingSupportConstant
      (kasteleynDressedDispersionSourceWith d.i.val (P.Wt d.i)) ≤ support
    rw [P.support_eq d.i]
  have hFastScale : (P.fast d.i).s₀.val = s.val := by rfl
  have hScale : (P.fast d.i).s₀.val ≤ capCorr := by
    rw [hFastScale]
    exact hCorrectionCap
  have hApplied := hOuter (P.K d.i).weights (P.fast d.i) hChart hSupport hScale
    d.y (P.O d.i d.y) (P.chart d.i d.y)
  rcases hApplied with ⟨⟨hCorrection, _⟩, _⟩
  exact ⟨κ, Ci, Cg, hκ, hCi, hCg, hCorrection⟩

/-- The joint datum's planar reserves expose the correction-shell control at the physical shell
scale. The support cap is fixed before member selection by the sibling selector. -/
theorem uvSectionS8JointMemberDatum_correctionShell_of_planarReserves
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) :
    ∃ κ Ci Cg : ℝ,
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
        κ (infraredScale (P.O d.i d.y).shell 0) Ci Cg) := by
  obtain ⟨κShell, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hCaps, hShell, hInverse⟩ :=
    uvSectionS8JointMemberPlanarReserves d
  rcases hShell with ⟨hCorrection, hNative, hPointCorrection, hPointNative⟩
  exact ⟨κShell, Ci, Cg, hCorrection⟩

/-- The actual pinned receiver row on the joint datum satisfies the weighted `hBw` estimate.
The common-rate side condition is `a ≤ floorRate`, and the section scale is `s'` in the member-cap
estimate. -/
theorem uvSectionS8JointMemberDatum_hBw_of_packetMemberCaps_and_floorRate
    {F : Family}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    {κ s' Cint Cgram ρ δ Ci' Cg' Cp' a : ℝ}
    (hC : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ s' Cint Cgram)
    (hCaps : VacuumPlanarMemberScaleCaps d.ε s' b ρ δ Cint Cgram Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hScale :
      (sourceFastSetup d.frame.family d.frame.member).s0.val = s')
    (hY : ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤ s')
    {Rinv : ℝ} (hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) Rinv)
    (hrate : 0 ≤ a) (hFastRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κ)
    (hExternalRate : floorRate * Real.sqrt s' ≤ P.C.externalExponent)
    (hRate : a ≤ floorRate) (hs : 0 < s') (hs1 : s' ≤ 1) (hCint : 0 ≤ Cint) :
    (∑' x : QuotientHexVertex (rgPeriodLattice d.T.basis),
      uvWeightedLeg d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
        (d.receiverRadius d.hReceiverPoint) a (s' / 2) 1
        (fun x => uvSectionOwnerDist d.T 0 x.1) x) ≤
      ENNReal.ofReal (2 * Fintype.card JetLeg * P.C.externalMass *
        (Real.exp a * (10 + 12 * Cint))) := by
  exact uvWeightedLeg_tsum_le_of_packetMember_caps_and_floorRate (Cg := Cgram)
    P d.i d.G d.frame
    (P.O d.i d.y) d.nativeIx (d.receiverRadius d.hReceiverPoint) hC hCaps hCi' hScale hY hR
    (d.hReceiverNonzero) hrate ⟨floorRate, d.hFloorRate⟩ hExternalRate hRate hFastRate hs hs1
    hCint d.y

end TiltedIsing.Impl.RG.Packet3
