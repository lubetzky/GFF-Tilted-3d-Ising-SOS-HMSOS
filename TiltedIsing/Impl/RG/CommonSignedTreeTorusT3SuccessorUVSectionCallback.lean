-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionCarrierProfileFromFamilyMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionGuardedCarrierMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionDecayReserves
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalAfterFloor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSelectionInputs
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionProfileAtReserves
import Mathlib.Tactic

/-! # Assemble the carrier-closed S-8 omission callback -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Pos" => {x : ℝ // 0 < x}

/-- Lowering the input-size exponent weakens the exceptional profile. -/
theorem s8ExceptionalReceiverProfile_mono_eta
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {S : S8Selection F W} {β : ℝ} {Nseed : ℕ}
    {ηsmall ηlarge A t KExc δ : ℝ} {x : S8ReceiverTuple S Nseed β}
    (hη : ηsmall ≤ ηlarge)
    (hProfile : S8ExceptionalReceiverProfile S β Nseed ηlarge A t KExc δ x) :
    S8ExceptionalReceiverProfile S β Nseed ηsmall A t KExc δ x := by
  dsimp only [S8ExceptionalReceiverProfile] at hProfile ⊢
  intro n i
  apply (ENNReal.tsum_le_tsum ?_).trans (hProfile n i)
  intro j
  have hProd :
      (∏ l : Fin (j.1+1), ENNReal.ofReal
        (Real.exp (ηsmall * vacuumTorusInputSize (j.2.val.1 l)))) ≤
      (∏ l : Fin (j.1+1), ENNReal.ofReal
        (Real.exp (ηlarge * vacuumTorusInputSize (j.2.val.1 l)))) := by
    apply Finset.prod_le_prod'
    intro l _
    have hSize : 0 ≤ vacuumTorusInputSize (j.2.val.1 l) := by
      cases j.2.val.1 l <;> simp [vacuumTorusInputSize]
    exact ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη hSize))
  exact mul_le_mul_of_nonneg_right hProd (by positivity)

/-- The selected inverse, shell, compensator, and receiver controls with the external
mass bound kept explicit, so the receiver column retains the same bound as the record. -/
theorem s8SelectedOmissionReserveControls_of_diagonalAt
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : Pos) (extBound : ℝ)
    (hGuards : S8SelectedReceiverGuards S pressure)
    (hDiagonal : S8SelectedLongNativeCapsDiagonalAt S pressure.val extBound)
    {β : ℝ} {Nseed : ℕ}
    (d : UVSectionS8JointMemberDatum F S.P β Nseed S.H.val S.floorRate.val
      S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val
      S.amp.val S.cm.val) :
    ∃ (R κ' s' Cint Cgram κ s c₁ cΓ κ₀ κ₁ : ℝ),
      VacuumPlanarMemberInverseReserves
        (sourceFastSetup d.frame.family d.frame.member) (S.P.O d.i d.y) R ∧
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (S.P.O d.i d.y)
          (movingNativeCorrectionSymbol (S.P.O d.i d.y))) κ' s' Cint Cgram) ∧
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (S.P.O d.i d.y)
          (vacuumPlanarSectionDiagonal (S.P.O d.i d.y) 0)) κ s c₁ cΓ) ∧
      s ≤ 1 ∧ 0 ≤ κ₀ ∧ 0 ≤ κ₁ ∧
      (∀ w, ‖lastMode_compensatingJetCoefficient
        (sourceFastSetup d.frame.family d.frame.member) w none‖ ≤ κ₀) ∧
      (∀ w, ‖lastMode_compensatingJetCoefficient
          (sourceFastSetup d.frame.family d.frame.member) w (some 0)‖ +
        ‖lastMode_compensatingJetCoefficient
          (sourceFastSetup d.frame.family d.frame.member) w (some 1)‖ ≤ κ₁) ∧
      2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1 ∧
      (d.toPhysicalDatum).receivingRadius ≠ 0 ∧
      uvExternalL1 d.T (S.P.cut d.i) d.G.twist *
        uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ 3 * extBound := by
  classical
  unfold S8SelectedLongNativeCapsDiagonalAt at hDiagonal
  rcases hDiagonal with
    ⟨M, κline, CiDiag, CgDiag, c₁, hExtBound, hExternalBound, hChartReserve,
      hM, hκline, hCiDiag, hCgDiag, hc₁, hCiLe, hReceiverCap, hFastRate,
      hFloorRate, hFor⟩
  rcases hFor d.i d.y with
    ⟨_hColumnAll, hInversePacket, hDiagonalShell, _hSummable, _hYSmall, _hBudget⟩
  have hInverse : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) (S.P.O d.i d.y) M := by
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    exact hInversePacket
  rcases hGuards.correctionShell with
    ⟨CiCorr, CgCorr, CpCorr, hCiCorr, hCgCorr, hGamma, hCorrectionFor⟩
  have hCorrection := (hCorrectionFor d.i d.y).1
  have hCorrectionShell : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing (S.P.O d.i d.y)
        (movingNativeCorrectionSymbol (S.P.O d.i d.y)))
      S.κ.val (infraredScale (S.P.O d.i d.y).shell 0) CiCorr CgCorr) := by
    simpa only [show (S.P.O d.i d.y) = S.P.O d.i d.y from rfl] using hCorrection
  have hSetupScale :
      (sourceFastSetup d.frame.family d.frame.member).s0.val = S.s.val := by
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    rfl
  have hSetupSmall :
      (sourceFastSetup d.frame.family d.frame.member).s0.val ≤ 1 := by
    rw [hSetupScale]
    exact hGuards.scale_le_one
  have hSetupY :
      ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤
        S.b * (sourceFastSetup d.frame.family d.frame.member).s0.val := by
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    rw [show (sourceFastSetup (S.P.fast d.i) d.y).y = d.y.val by rfl,
      show (sourceFastSetup (S.P.fast d.i) d.y).s0.val = S.s.val by rfl]
    exact (vacuumPlanar_memberParameter_norm_le d.y.val).trans d.y.property
  obtain ⟨hκ₀Cap, hκ₁Cap⟩ := uvSectionLongNativeCompensatorCaps_of_jointMember
    d hSetupSmall hSetupY
  let κ₀ : ℝ := 6 * S.b * S.s.val
  let κ₁ : ℝ := 12 * S.b * S.s.val
  have hb : 0 ≤ S.b := le_of_lt S.P.hb
  have hκ₀ : 0 ≤ κ₀ := by
    dsimp [κ₀]
    exact mul_nonneg (mul_nonneg (by norm_num) hb) S.s.property.le
  have hκ₁ : 0 ≤ κ₁ := by
    dsimp [κ₁]
    exact mul_nonneg (mul_nonneg (by norm_num) hb) S.s.property.le
  have hN : 0 < (Fintype.card JetMultiIndex : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨JetMultiIndex.zero⟩)
  have hReceiverCapDiag :
      S.b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * CiDiag) := by
    have hReceiverCapProd :
        S.b * (256 * (Fintype.card JetMultiIndex : ℝ) * c₁) ≤ 1 :=
      (le_div_iff₀ (by positivity :
        0 < 256 * (Fintype.card JetMultiIndex : ℝ) * c₁)).mp hReceiverCap
    apply (le_div_iff₀ (by positivity :
      0 < 256 * (Fintype.card JetMultiIndex : ℝ) * CiDiag)).2
    have hDen : 256 * (Fintype.card JetMultiIndex : ℝ) * CiDiag ≤
        256 * (Fintype.card JetMultiIndex : ℝ) * c₁ :=
      mul_le_mul_of_nonneg_left hCiLe (by positivity)
    calc
      _ ≤ S.b * (256 * (Fintype.card JetMultiIndex : ℝ) * c₁) :=
        mul_le_mul_of_nonneg_left hDen hb
      _ ≤ 1 := hReceiverCapProd
  have hReceiverColumn :
      uvReceivingColumnConst CiDiag S.s.val κ₀ κ₁ ≤ 3 := by
    dsimp [κ₀, κ₁]
    simpa only [hSetupScale] using
      (uvReceivingColumnConst_le_three_of_compensatorNorm
        (sourceFastSetup d.frame.family d.frame.member) hSetupSmall hCiDiag hb hSetupY
        hReceiverCapDiag)
  have hSmallness :
      2 * (Fintype.card JetMultiIndex * (CiDiag / S.s.val)) *
        (κ₀ + S.s.val * κ₁) < 1 := by
    have hEq :
        2 * (Fintype.card JetMultiIndex * (CiDiag / S.s.val)) *
            (κ₀ + S.s.val * κ₁) =
          12 * (Fintype.card JetMultiIndex : ℝ) * CiDiag * S.b +
            24 * (Fintype.card JetMultiIndex : ℝ) * CiDiag * S.b * S.s.val := by
      dsimp [κ₀, κ₁]
      field_simp [ne_of_gt S.s.property]
      ring
    rw [hEq]
    have hProductNonneg :
        0 ≤ (Fintype.card JetMultiIndex : ℝ) * CiDiag * S.b :=
      mul_nonneg (mul_nonneg hN.le hCiDiag.le) hb
    have hTerm :
        12 * (Fintype.card JetMultiIndex : ℝ) * CiDiag * S.b +
          24 * (Fintype.card JetMultiIndex : ℝ) * CiDiag * S.b * S.s.val ≤
        36 * ((Fintype.card JetMultiIndex : ℝ) * CiDiag * S.b) := by
      nlinarith [mul_nonneg hProductNonneg
        (sub_nonneg.mpr hGuards.scale_le_one)]
    have hProductSmall :
        (Fintype.card JetMultiIndex : ℝ) * CiDiag * S.b ≤ 1 / 256 := by
      have hProductDen := (le_div_iff₀ (by positivity :
        0 < 256 * (Fintype.card JetMultiIndex : ℝ) * CiDiag)).mp hReceiverCapDiag
      nlinarith [hProductDen]
    calc
      _ ≤ 36 * ((Fintype.card JetMultiIndex : ℝ) * CiDiag * S.b) := hTerm
      _ ≤ (36 : ℝ) * (1 / 256) :=
        mul_le_mul_of_nonneg_left hProductSmall (by norm_num)
      _ < 1 := by norm_num
  have hColumnConstNonneg := uvReceivingColumnConst_nonneg hCiDiag
    S.s.property hκ₀ hκ₁ hSmallness
  have hExternalMass := uvExternalL1_le_member S.P d.i d.y d.T d.G.twist
  have hExternal : uvExternalL1 d.T (S.P.cut d.i) d.G.twist ≤ extBound :=
    hExternalMass.trans hExternalBound
  have hColumn : uvExternalL1 d.T (S.P.cut d.i) d.G.twist *
      uvReceivingColumnConst CiDiag S.s.val κ₀ κ₁ ≤ 3 * extBound := by
    calc
      _ ≤ extBound * uvReceivingColumnConst CiDiag S.s.val κ₀ κ₁ :=
        mul_le_mul_of_nonneg_right hExternal hColumnConstNonneg
      _ ≤ extBound * 3 := mul_le_mul_of_nonneg_left hReceiverColumn hExtBound.le
      _ = 3 * extBound := by ring
  refine ⟨M, S.κ.val, infraredScale (S.P.O d.i d.y).shell 0,
    CiCorr, CgCorr, κline, S.s.val, CiDiag, CgDiag, κ₀, κ₁,
    hInverse, hCorrectionShell, hDiagonalShell, hGuards.scale_le_one,
    hκ₀, hκ₁, ?_, ?_, hSmallness, ?_, hColumn⟩
  · simpa only [κ₀] using hκ₀Cap
  · simpa only [κ₁] using hκ₁Cap
  · rw [UVSectionS8JointMemberDatum.toPhysicalDatum_receivingRadius d]
    exact d.hReceiverNonzero

/-- Assemble the omission inputs from the carrier-closed callback binders, the 
extension-bound family record and ratio cap, the selector cap `S.A ≤ p/16`, and the 
selected-site exceptional profile at `p.val / 16`. The result uses the exact stopped rate. -/
theorem uvSectionS8Y102Inputs_of_carrierClosed_withSelectedExceptionalProfile
    {F : Family} {hF : Admissible F}
    {hL : TiltedIsing.Impl.Dimers.FreeLiquidLawExistenceInput}
    {hP : TiltedIsing.Impl.Dimers.HoneycombTorusParitySignInput}
    (S : S8Selection F (s8PreparedWeightSet_exactChart F hF))
    (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (hGuards : S8SelectedReceiverGuards S p)
    (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
    (hReceive : S8NativeSectionReceiver S N)
    (hSite : S8SelectedSiteBudgetWithStencil S p N lo hlo)
    (hLongCaps : S8SelectedLongNativeCaps S p.val)
    (_hFamilyMass : UVSectionLongNativeFamilyMassInputs S p N lo hlo)
    (hRatio : S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4)
    (hA : S.A.val ≤ p.val / 16)
    (hExceptional :
      let hWithExtBound :=
        uvSectionLongNativeFamilyMassInputs_of_selectedContracts_withExtBound
          S p N lo hlo hGuards hLongCaps hSite
      let C : UVSectionLongNativeFamilyMassInputs S p N lo hlo :=
        Classical.choose hWithExtBound
      ∀ᶠ β : ℝ in atTop,
        ∀ _hβ : β ∈ (F.D.slice β).betaRange,
          ∃ k : ℕ, ∀ Nseed : ℕ, max N k ≤ Nseed →
            ∀ x : S8ReceiverTuple S Nseed β,
              S8ExceptionalReceiverProfile S β Nseed
                (p.val / 16) S.s.val S.s.val
                (C.Bsite * (2 * C.legBound / S.s.val))
                (coefficientRgMovingScale S.Cd.val S.cd.val β) x ∧
              S8ExceptionalReceiverReserve S β Nseed
                (p.val / 16)
                (min (p.val / 4) (S.κ.val * Real.sqrt (2 * S.H.val))) x) :
    ∃ (Nsite : ℝ → ℕ) (rate : Pos) (budget : ℝ≥0)
      (Kroot Ksize Abar tRoot : ℝ),
      0 ≤ Kroot ∧ 0 ≤ Ksize ∧ 0 < Abar ∧ 0 < tRoot ∧
      (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot) < 1 ∧
      ((Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 *
        (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
          (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
          (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) +
      (Ksize * (S.s.val / 2)⁻¹^2 *
        (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
          (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
          (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) ≤ (budget : ℝ) ∧
      ∀ᶠ β : ℝ in atTop, ∀ Nseed : ℕ, max N (Nsite β) ≤ Nseed →
        ∀ x : S8ReceiverTuple S Nseed β,
          S8SelectedOmissionProfileInputs S β
            (Classical.choose hStopped.compensated)
            rate.val Kroot Ksize Abar tRoot
            (s8DatumOfTuple S x).toPhysicalDatum := by
  classical
  let hWithExtBound :=
    uvSectionLongNativeFamilyMassInputs_of_selectedContracts_withExtBound
      S p N lo hlo hGuards hLongCaps hSite
  let C : UVSectionLongNativeFamilyMassInputs S p N lo hlo :=
    Classical.choose hWithExtBound
  have hCExist := Classical.choose_spec hWithExtBound
  let extBound : ℝ := Classical.choose hCExist
  have hCapsAndEq := Classical.choose_spec hCExist
  rcases hCapsAndEq with ⟨hDiagonalAt, hCext⟩
  have hExceptional' := hExceptional
  dsimp only [hWithExtBound, C] at hExceptional'
  have hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
  have hsc : 0 < S.s.val / 2 := by positivity [S.s.property]
  rcases Classical.choose_spec hStopped.compensated with
    ⟨_, _, hCompEta, _hCompCi, _hCompCg, hCompA,
      _hCompRho, _hCompKernel⟩
  let η : ℝ := Classical.choose hStopped.compensated
  have hEtaPos : 0 < η := by
    simpa only [η] using hCompEta
  have hScaleNonneg : 0 ≤ 4 * S.κ.val * Real.sqrt S.s.val :=
    mul_nonneg (mul_nonneg (by norm_num) S.κ.property.le) (Real.sqrt_nonneg _)
  have hEtaLePressure : η ≤ p.val / 16 := by
    calc
      η ≤ 4 * S.κ.val * Real.sqrt S.s.val + η :=
        by linarith [hScaleNonneg]
      _ ≤ S.A.val := by simpa only [η] using hCompA
      _ ≤ p.val / 16 := hA
  let rateValue : ℝ := min (p.val / 4) (S.κ.val * Real.sqrt (2 * S.H.val))
  have hRateValue : 0 < rateValue := by
    dsimp [rateValue]
    apply lt_min
    · positivity [p.property]
    · positivity [S.κ.property, S.H.property]
  let Nexc : ℕ := ⌈(4 * rateValue^2 * (S.s.val / 2)) /
    (η^2 * F.D.cstar^2)⌉₊
  have hNexc : (4 * rateValue^2 * (S.s.val / 2)) /
      (η^2 * F.D.cstar^2) ≤ (Nexc : ℝ) := by
    dsimp only [Nexc]
    exact Nat.le_ceil _
  let rate : Pos := ⟨rateValue, hRateValue⟩
  let Abar : ℝ := 3 * C.extBound
  have hAbar : 0 < Abar := by dsimp [Abar]; positivity [C.hExt]
  have hCarrierRatio :
      (S.ρ * Real.sqrt (S.s.val / 2)) *
        (Abar / (4 * S.ρ * Real.sqrt (S.s.val / 2) * C.extBound)) < 1 := by
    have hroot : Real.sqrt (S.s.val / 2) ≠ 0 := (Real.sqrt_pos.2 hsc).ne'
    have hρne : S.ρ ≠ 0 := hρ.ne'
    have hCne : C.extBound ≠ 0 := ne_of_gt C.hExt
    rw [show Abar = 3 * C.extBound by rfl]
    field_simp [hroot, hρne, hCne]
    norm_num
  obtain ⟨carrierBudget, Kroot, tRoot, Ncarrier, hCarrierBudget,
      hKrootEq, htRootEq, hKroot, htRoot, hProfileRatio, hCarrierProfile⟩ :=
    uvSectionS8SelectedCarrierProfileAfterFloor_of_familyInputs
      S p N lo hlo hGuards hStopped hReceive hSite hLongCaps C Abar hAbar hCarrierRatio
  have hScaleRatio : 4 * (S.ρ * Real.sqrt (S.s.val / 2)) ≤ 3 := by
    nlinarith [hRatio]
  have hRootLe : tRoot ≤ Abar := by
    rw [htRootEq]
    dsimp [Abar]
    have hmul := mul_le_mul_of_nonneg_right hScaleRatio C.hExt.le
    nlinarith [hmul]
  have hAt : 1 ≤ Abar / tRoot := by
    apply (le_div_iff₀ htRoot).2
    simpa only [one_mul] using hRootLe
  have hKsize : 0 ≤ C.Bsite * (2 * C.legBound / S.s.val) := by
    exact mul_nonneg C.hBsite.le
      (div_nonneg (mul_nonneg (by norm_num) C.hLegBound) S.s.property.le)
  let Ksize : ℝ := C.Bsite * (2 * C.legBound / S.s.val)
  let q : ℝ := (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot)
  have hq : q = (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot) := rfl
  have hq0 : 0 ≤ q := by dsimp [q]; positivity [S.rho]
  have hq1 : q < 1 := by simpa only [q, hq] using hProfileRatio
  have hqDen : 0 < 1 - q := by linarith
  let geom : ℝ := q^2 * (2 - q) / (1 - q)^2
  have hGeom : 0 ≤ geom := by
    dsimp [geom]
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg q) (by linarith)
    · exact sq_nonneg (1 - q)
  let budgetReal : ℝ :=
    ((Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 * geom) +
      (Ksize * (S.s.val / 2)⁻¹^2 * geom)
  have hBudgetReal : 0 ≤ budgetReal := by
    dsimp [budgetReal]
    positivity [hKroot, hKsize, hGeom, hAbar.le]
  let budget : ℝ≥0 := ⟨budgetReal, hBudgetReal⟩
  let NpinFloor (β : ℝ) (k : ℕ) : Prop :=
    ∀ hβ : β ∈ (F.D.slice β).betaRange,
      ∀ Nseed : ℕ, max N k ≤ Nseed →
        ∀ x : S8ReceiverTuple S Nseed β,
          S8ExceptionalReceiverProfile S β Nseed η S.s.val S.s.val Ksize
            (coefficientRgMovingScale S.Cd.val S.cd.val β) x ∧
          S8ExceptionalReceiverReserve S β Nseed η rateValue x
  have hExceptionalFloor : ∀ᶠ β : ℝ in atTop, ∃ k : ℕ, NpinFloor β k := by
    filter_upwards [hExceptional'] with β hβ
    by_cases hRange : ∃ hβ : β ∈ (F.D.slice β).betaRange, True
    · let hβ₀ : β ∈ (F.D.slice β).betaRange := Classical.choose hRange
      obtain ⟨k, hk⟩ := hβ hβ₀
      refine ⟨max k Nexc, ?_⟩
      intro hβ' Nseed hSeed x
      have hEq : hβ' = hβ₀ := Subsingleton.elim _ _
      subst hβ'
      have hkSeed : max N k ≤ Nseed :=
        (max_le_max le_rfl (le_max_left k Nexc)).trans hSeed
      have hNexcSeed : Nexc ≤ Nseed :=
        (le_trans (le_max_right k Nexc)
          (le_max_right N (max k Nexc))).trans hSeed
      have hAtPressure := hk Nseed hkSeed x
      have hProfile := s8ExceptionalReceiverProfile_mono_eta
        hEtaLePressure hAtPressure.1
      have hSeed' : (4 * rateValue^2 * (S.s.val / 2)) /
          (η^2 * F.D.cstar^2) ≤ (Nseed : ℝ) :=
        hNexc.trans (by exact_mod_cast hNexcSeed)
      have hReserve := selectedOmissionExceptionalReserve_pointwise_of_scaleFloor
        S Nseed hEtaPos hRateValue.le hSeed' β x
      simpa only [η, Ksize, rateValue] using ⟨hProfile, hReserve⟩
    · refine ⟨0, ?_⟩
      intro hβ' Nseed hSeed x
      exact (hRange ⟨hβ', trivial⟩).elim
  let Npin : ℝ → ℕ := fun β =>
    if h : ∃ k : ℕ, NpinFloor β k then Classical.choose h else 0
  let Nsite : ℝ → ℕ := fun β => max (Ncarrier β) (Npin β)
  have hPinAt : ∀ᶠ β : ℝ in atTop, NpinFloor β (Npin β) := by
    filter_upwards [hExceptionalFloor] with β hβ
    dsimp [Npin]
    rw [dif_pos ⟨Classical.choose hβ, hβ.choose_spec⟩]
    exact Classical.choose_spec ⟨Classical.choose hβ, hβ.choose_spec⟩
  have hInputs : ∀ᶠ β : ℝ in atTop,
      ∀ Nseed : ℕ, max N (Nsite β) ≤ Nseed →
        ∀ x : S8ReceiverTuple S Nseed β,
          S8SelectedOmissionProfileInputs S β η rateValue Kroot Ksize Abar tRoot
            (s8DatumOfTuple S x).toPhysicalDatum := by
    filter_upwards [hCarrierProfile, hPinAt] with β hCarrierβ hPinβ
    intro Nseed hNseed x
    have hNcarrier : max N (Ncarrier β) ≤ Nseed := by
      exact (max_le_max le_rfl (le_max_left (Ncarrier β) (Npin β))).trans hNseed
    have hNpin : max N (Npin β) ≤ Nseed := by
      exact (max_le_max le_rfl (le_max_right (Ncarrier β) (Npin β))).trans hNseed
    have hCarrierHere := hCarrierβ Nseed hNcarrier x
    have hPinHere := hPinβ x.p.hβ Nseed hNpin x
    rcases hPinHere with ⟨hExceptionalProfile, hExceptionalReserve⟩
    let d := s8DatumOfTuple S x
    rcases s8SelectedOmissionReserveControls_of_diagonalAt
        S p extBound hGuards hDiagonalAt d with
      ⟨R, κ', s', Cint, Cgram, κ, s, c₁, cΓ, κ₀, κ₁,
        hInverse, hShellLong, hShellDiag, hsOne, hκ₀, hκ₁,
        hCoeffZero, hCoeffOne, hSmall, hRadius, hColumnRaw⟩
    have hColumn : uvExternalL1 d.T (S.P.cut d.i) d.G.twist *
        uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Abar := by
      calc
        _ ≤ 3 * extBound := hColumnRaw
        _ = Abar := by
          dsimp [Abar]
          rw [hCext]
    have hDelta := s8ExceptionalMovingScale_nonneg S β
    have hLongReserve := s8SelectedOmissionLongReserve_of_receiver S x
      (min_le_right (p.val / 4) (S.κ.val * Real.sqrt (2 * S.H.val)))
    have hSizeProfile : S8ExceptionalReceiverProfile S β Nseed η Abar tRoot
        Ksize (coefficientRgMovingScale S.Cd.val S.cd.val β) x := by
      dsimp only [S8ExceptionalReceiverProfile] at hExceptionalProfile ⊢
      intro n i
      have hPinProfile := hExceptionalProfile n i
      have hPow : 1 ≤ (Abar / tRoot)^(n + 2) := by
        exact one_le_pow₀ hAt
      have hCoefficient : Ksize * coefficientRgMovingScale S.Cd.val S.cd.val β *
          1^(n + 2) ≤ Ksize * coefficientRgMovingScale S.Cd.val S.cd.val β *
            (Abar / tRoot)^(n + 2) := by
        exact mul_le_mul_of_nonneg_left (by simpa using hPow)
          (mul_nonneg hKsize hDelta)
      have hPinProfile' :
          (∑' j : Σ k : ℕ, UVNativeFieldHistory d.toPhysicalDatum.T k,
            (∏ l : Fin (j.1 + 1), ENNReal.ofReal
              (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
            uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β
              d.toPhysicalDatum.ξ d.toPhysicalDatum.hT d.toPhysicalDatum.G
              d.toPhysicalDatum.frame (S.P.O d.toPhysicalDatum.i d.toPhysicalDatum.y)
              d.toPhysicalDatum.nativeIx (S.P.cut d.toPhysicalDatum.i)
              d.toPhysicalDatum.receivingRadius i j.2) ≤
          ENNReal.ofReal (Ksize * coefficientRgMovingScale S.Cd.val S.cd.val β *
            1^(n + 2)) := by
        simpa only [div_self (ne_of_gt S.s.property), one_pow] using hPinProfile
      have hENNReal := ENNReal.ofReal_le_ofReal hCoefficient
      simpa only [div_self (ne_of_gt S.s.property), one_pow] using
        hPinProfile'.trans hENNReal
    have hRateBound : rateValue ≤ S.κ.val * Real.sqrt (2 * S.H.val) := by
      dsimp [rateValue]
      exact min_le_right _ _
    have hLongReserve' :
        Real.exp (-((S.κ.val * Real.sqrt (48 * S.H.val ^ 2)) *
          Real.sqrt ((S.s.val / 2) * (vacuumTreeSystole d.toPhysicalDatum.T / 4)))) ≤
        Real.exp (-rateValue * Real.sqrt
          ((d.toPhysicalDatum.T.scale : ℝ) * (S.s.val / 2))) := by
      simpa only [d] using hLongReserve
    have hExceptionalReserve' :
        Real.exp (-(η / 2) *
          ((F.D.slice β).cstar * (d.toPhysicalDatum.T.scale : ℝ))) ≤
        Real.exp (-rateValue * Real.sqrt
          ((d.toPhysicalDatum.T.scale : ℝ) * (S.s.val / 2))) := by
      dsimp only [S8ExceptionalReceiverReserve, d] at hExceptionalReserve
      convert hExceptionalReserve using 1 <;> congr 1 <;> ring
    unfold S8SelectedOmissionProfileInputs
    exact ⟨R, κ', s', Cint, Cgram, κ, s, c₁, cΓ, κ₀, κ₁,
      hInverse, hShellLong, hShellDiag, hsOne, hCoeffZero,
      hCoeffOne, hSmall, hRadius, hColumn, hCarrierHere, hSizeProfile,
      hLongReserve', hExceptionalReserve'⟩
  refine ⟨Nsite, rate, budget, Kroot, Ksize, Abar, tRoot,
    hKroot, hKsize, hAbar, htRoot, hProfileRatio, ?_, hInputs⟩
  change budgetReal ≤ budgetReal
  exact le_rfl

end TiltedIsing.Impl.RG.Packet3
