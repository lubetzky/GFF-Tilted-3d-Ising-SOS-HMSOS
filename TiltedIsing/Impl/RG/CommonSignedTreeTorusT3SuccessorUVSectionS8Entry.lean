-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneOddVanishing
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceJointPlaneExitProvider
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceJointPlaneExitRateCappedReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyPlaneExitPositiveReindex
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalJointMemberInput
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalFixedActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMatrixPatch
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalRate
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSelectorCap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CriticalFlowProposition10
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceMatchedBase
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourcePlanarSeed
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalSelector
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalShellGram
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOuterRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorAlgebra
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorVacuum
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceFrame
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldDerivativeSignedLimitsOnMember
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8ReceiverOutput
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSelectedProvider
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVCoordinateWindows

/-! # Selection and principal component for the physical S-8 entry -/

public section

namespace TiltedIsing.Impl.RG.Packet3
open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal FirstSourceGaussianBanach Topology
attribute [local instance] siteVacuumRing siteVacuumExternalSMul
local instance s8EntryOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "𝓕" => SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))
local notation "Rows₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8ReceiverTuple.rows sel x)
local notation "T₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8SelectorPoint.T (S8ReceiverTuple.p x))
variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet}

variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
variable (S : S8Selection F W)

private theorem s8_reserveCaps
    (W : CoefficientRgCompactLiquidWeightSet)
    (support exteriorRate pr extBound c₁ : ℝ)
    (hSupport : 0 < support) (hExterior : 0 < exteriorRate) (hpr : 0 < pr)
    (hExtBound : 0 < extBound) (hc₁ : 0 < c₁) (ε : ConditionalRGDegreeParameter)
    {capLine κline Ci Cg : ℝ} (hcapLine : 0 < capLine) (hκline : 0 < κline)
    (hCi : 0 < Ci)
    (hLine : ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
      F.source.chart = kasteleynFamilyChart w →
      firstStepFamilyMovingSupportConstant F.source ≤ support → F.s₀.val ≤ capLine →
      ∀ z O, S2PhysicalChart F z O →
        Nonempty (JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
          κline (sourceFastSetup F z).s0.val Ci Cg)) :
    ∃ capScale capB : Pos,
      ∀ {s : Pos} {b : ℝ} (P : VacuumPacketOneMember W support s b),
        s.val ≤ capScale.val → b ≤ capB.val → P.C.externalMass ≤ extBound →
        (∀ _i : W.weights, exteriorRate * Real.sqrt s.val ≤ P.C.externalExponent ∧
          exteriorRate * Real.sqrt s.val ≤ P.C.rowExponent) →
        b ≤ 1 ∧ b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁) ∧
        pr / 16 + 2 * ((2 * Real.sqrt (s.val / 2) * (4 * extBound)) * (4 * Real.exp 4)) +
          2 * (pr / 32) ≤ pr / 4 ∧
        (∀ (i : W.weights) (_z : DressedSourceParameter s.val b) T twist,
          uvExternalL1 T (P.cut i) twist *
            uvReceivingColumnConst c₁ s.val (6 * b * s.val) (12 * b * s.val) ≤ 4 * extBound) ∧
        ∃ M : ℝ, 0 ≤ M ∧
          ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
            VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) z) (P.O i z) M ∧
            Nonempty (JetKernelTreeShellControl
              (sourceRGShellPairing (P.O i z) (vacuumPlanarSectionDiagonal (P.O i z) 0))
              (min κline exteriorRate) s.val Ci Cg) ∧
            Summable (fun x : ℤ × ℤ =>
              firstIntegrationSpatialWeight
                (((min κline exteriorRate) / Real.sqrt (Real.sqrt 2)) *
                  Real.sqrt (s.val / 2)) x * ‖dressedSourceFastSpatialMatrixElement (P.fast i) z x‖) ∧
            ‖(sourceFastSetup (P.fast i) z).y‖ ≤ s.val ∧
            4 * (Ci * 4 ^ jetMaxOrder) * s.val ≤ 1 / 2 := by
  obtain ⟨capInv, M, hcapInv, hM₀, hInverse⟩ :=
    uvPrincipal_memberInverseReserves_uniform ε support pr hSupport hpr
  obtain ⟨capSmall, hcapSmall, hSmall⟩ := uvPrincipal_lineSmallness_of_scale Ci hCi.le
  let reserveCap := 2 * ((pr / 8) / (8 * Real.exp 4 * 2 * (4 * extBound) + 1)) ^ 2
  have hReserveCap : 0 < reserveCap := by dsimp only [reserveCap]; positivity
  let receiverCap := 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁)
  have hCard : 0 < (Fintype.card JetMultiIndex : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨JetMultiIndex.zero⟩)
  have hReceiverCap : 0 < receiverCap := by dsimp only [receiverCap]; positivity
  let capScale := min (min reserveCap 1) (min capInv (min capLine capSmall))
  let capB := min 1 receiverCap
  refine ⟨⟨capScale, lt_min (lt_min hReserveCap one_pos)
    (lt_min hcapInv (lt_min hcapLine hcapSmall))⟩,
    ⟨capB, lt_min one_pos hReceiverCap⟩, ?_⟩
  intro s b P hs hb hMass hExp
  have hsReserve : s.val ≤ reserveCap :=
    (hs.trans (min_le_left ..)).trans (min_le_left ..)
  have hsOne : s.val ≤ 1 :=
    (hs.trans (min_le_left ..)).trans (min_le_right ..)
  have hsInv : s.val ≤ capInv :=
    (hs.trans (min_le_right ..)).trans (min_le_left ..)
  have hsShell : s.val ≤ capLine :=
    ((hs.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
  have hsSmall : s.val ≤ capSmall :=
    ((hs.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
  have hbOne : b ≤ 1 := hb.trans (min_le_left ..)
  have hbReceiver : b ≤ receiverCap := hb.trans (min_le_right ..)
  let reserveDen := 8 * Real.exp 4 * 2 * (4 * extBound) + 1
  let reserveQuotient := (pr / 8) / reserveDen
  have hsReserveQuotient : s.val / 2 ≤ reserveQuotient ^ 2 := by
    have hs' : s.val ≤ 2 * reserveQuotient ^ 2 := by
      dsimp only [reserveCap, reserveQuotient, reserveDen] at hsReserve ⊢
      exact hsReserve
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    linarith only [hs']
  have hmargin : pr / 4 - pr / 16 - 2 * (pr / 32) = pr / 8 := by ring
  have hscale : s.val / 2 ≤
      ((pr / 4 - pr / 16 - 2 * (pr / 32)) / reserveDen) ^ 2 := by
    rw [hmargin]
    simpa only [reserveQuotient, reserveDen] using hsReserveQuotient
  have hGeneralReserve := uvGeneralDegree_reserve_of_scale_le
    (η := pr / 16) (v := pr / 32) (rate := pr / 4) (ρ := 2) (G := 4 * extBound)
    (s := s.val / 2) (by norm_num) (mul_nonneg (by norm_num) hExtBound.le)
    (div_nonneg s.property.le (by norm_num))
    (by linarith only [hpr]) hscale
  have hReserve : pr / 16 +
      2 * ((2 * Real.sqrt (s.val / 2) * (4 * extBound)) * (4 * Real.exp 4)) +
        2 * (pr / 32) ≤ pr / 4 := by
    simpa only [mul_assoc] using hGeneralReserve
  have hA : ∀ (i : W.weights) (z : DressedSourceParameter s.val b) (T : RGTorusShape)
      (twist : Fin 3 → ℂ),
      uvExternalL1 T (P.cut i) twist *
        uvReceivingColumnConst c₁ s.val (6 * b * s.val) (12 * b * s.val) ≤ 4 * extBound := by
    intro i z T twist
    let setup := sourceFastSetup (P.fast i) z
    have hsetupScale : setup.s0.val = s.val := rfl
    have hsetupSmall : setup.s0.val ≤ 1 := hsetupScale ▸ hsOne
    have hparam : ‖setup.y‖ ≤ b * setup.s0.val := by
      have hy : setup.y = z.val := by rfl
      rw [hy, hsetupScale]
      exact (vacuumPlanar_memberParameter_norm_le z.val).trans z.property
    have hcol := uvReceivingColumnConst_le_four_of_compensatorNorm setup hsetupSmall
      hc₁ P.hb.le hparam hbReceiver
    have hκ₀ : 0 ≤ 6 * b * s.val :=
      mul_nonneg (by positivity [P.hb]) s.property.le
    have hκ₁ : 0 ≤ 12 * b * s.val :=
      mul_nonneg (by positivity [P.hb]) s.property.le
    have hq : 2 * ((Fintype.card JetMultiIndex : ℝ) * (c₁ / s.val)) *
        (6 * b * s.val + s.val * (12 * b * s.val)) < 1 := by
      simpa only [setup, hsetupScale, mul_assoc, mul_left_comm, mul_comm] using hcol.1
    have hcol' : uvReceivingColumnConst c₁ s.val (6 * b * s.val) (12 * b * s.val) ≤ 4 := by
      simpa only [setup, hsetupScale, mul_assoc, mul_left_comm, mul_comm] using hcol.2
    have hcolNonneg := uvReceivingColumnConst_nonneg hc₁ s.property hκ₀ hκ₁ hq
    have hExternal := uvExternalL1_le_member P i z T twist
    calc
      _ ≤ P.C.externalMass * uvReceivingColumnConst c₁ s.val (6 * b * s.val)
          (12 * b * s.val) := mul_le_mul_of_nonneg_right hExternal hcolNonneg
      _ ≤ extBound * uvReceivingColumnConst c₁ s.val (6 * b * s.val)
          (12 * b * s.val) := mul_le_mul_of_nonneg_right hMass hcolNonneg
      _ ≤ extBound * 4 := mul_le_mul_of_nonneg_left hcol' (by positivity)
      _ = 4 * extBound := by ring
  have hInverseOut : ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
      VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) z) (P.O i z) M := by
    intro i z
    have hChart : S2PhysicalChart (P.fast i) z (P.O i z) := P.chart i z
    have hScale : (P.fast i).s₀.val ≤ capInv := by
      change s.val ≤ capInv
      exact hsInv
    have hsourceScale : firstStepFamilyMovingSupportConstant (P.fast i).source *
        (P.fast i).s₀.val ≤ P.d := by
      change firstStepFamilyMovingSupportConstant
        (kasteleynDressedDispersionSourceWith i.val (P.Wt i)) * s.val ≤ P.d
      rw [P.support_eq i, P.d_eq]
    have hsupport : firstStepFamilyMovingSupportConstant (P.fast i).source ≤ support := by
      change firstStepFamilyMovingSupportConstant
        (kasteleynDressedDispersionSourceWith i.val (P.Wt i)) ≤ support
      rw [P.support_eq i]
    have hchart : (P.fast i).source.chart = kasteleynFamilyChart i.val := by rfl
    exact hInverse P.C i.val (P.fast i) z (P.O i z) (P.K i) P.d hchart hsupport
      hsourceScale (P.inside i) hScale hChart (P.covariance_eq i z)
  have hShellOut : ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (P.O i z) (vacuumPlanarSectionDiagonal (P.O i z) 0))
        (min κline exteriorRate) s.val Ci Cg) := by
    intro i z
    obtain ⟨C⟩ := hLine i.val (P.fast i) (by rfl) (P.support_eq i).le
      hsShell z (P.O i z) (P.chart i z)
    have hs0 : (sourceFastSetup (P.fast i) z).s0.val = s.val := rfl
    simpa only [hs0] using
      (⟨C.shrinkSpatialExponent (lt_min hκline hExterior).le (min_le_left ..)⟩ :
        Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing (P.O i z) (vacuumPlanarSectionDiagonal (P.O i z) 0))
          (min κline exteriorRate) (sourceFastSetup (P.fast i) z).s0.val Ci Cg))
  have hFastSpatial : ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
      Summable (fun x : ℤ × ℤ =>
        firstIntegrationSpatialWeight
          (((min κline exteriorRate) / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2)) x *
          ‖dressedSourceFastSpatialMatrixElement (P.fast i) z x‖) := by
    intro i z
    have hExp : exteriorRate * Real.sqrt s.val ≤ P.C.rowExponent := (hExp i).2
    have hScale := Real.sqrt_le_sqrt (half_le_self s.property.le)
    have hden : 1 ≤ Real.sqrt (Real.sqrt 2) := by norm_num [Real.sqrt_le_iff]
    have hκ : min κline exteriorRate / Real.sqrt (Real.sqrt 2) ≤ exteriorRate := by
      apply (div_le_iff₀ (by positivity)).2
      calc min κline exteriorRate ≤ exteriorRate := min_le_right ..
        _ ≤ exteriorRate * Real.sqrt (Real.sqrt 2) := by
          nlinarith [mul_nonneg hExterior.le (Real.sqrt_nonneg (Real.sqrt 2))]
    have hWeight : ((min κline exteriorRate / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2)) ≤
        exteriorRate * Real.sqrt s.val := by
      calc
        _ ≤ exteriorRate * Real.sqrt (s.val / 2) :=
          mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _)
        _ ≤ exteriorRate * Real.sqrt s.val := mul_le_mul_of_nonneg_left hScale hExterior.le
    have hRowExponent :
        ((min κline exteriorRate) / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2) ≤
          P.C.rowExponent := hWeight.trans hExp
    exact uvPrincipalFastKernel_hb (κ' := min κline exteriorRate) (s₀' := s.val)
      (P.K i) z (P.fast i) z (P.covariance_eq i z)
      (lt_min hκline hExterior).le s.property.le hRowExponent
  have hparOut : ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
      ‖(sourceFastSetup (P.fast i) z).y‖ ≤ s.val := by
    intro i z
    have hy : (sourceFastSetup (P.fast i) z).y = z.val := by rfl
    rw [hy]
    calc
      ‖z.val‖ ≤ physicalChartParameterNorm z.val := vacuumPlanar_memberParameter_norm_le _
      _ ≤ b * s.val := z.property
      _ ≤ s.val := mul_le_of_le_one_left s.property.le hbOne
  have hsmallOut : ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
      4 * (Ci * 4 ^ jetMaxOrder) * s.val ≤ 1 / 2 := by
    intro i z
    exact hSmall s.val s.property.le hsSmall
  exact ⟨hbOne, hbReceiver, hReserve, hA, M, hM₀,
    fun i z => ⟨hInverseOut i z, hShellOut i z, hFastSpatial i z, hparOut i z, hsmallOut i z⟩⟩

private theorem s8SpatialWeightForLongPrincipal
    {κworkBase Dlong exteriorRate κprincipal κShell κres : ℝ}
    (hκworkBase : 0 < κworkBase) (hDlong : 0 < Dlong) (hExterior : 0 < exteriorRate)
    (hPrincipal : 0 < κprincipal) (hκShell : 0 < κShell) (hκres : 0 < κres) :
    ∃ κwork > 0, κwork ≤ κworkBase ∧
      let aLong := Dlong * κwork / 2
      3 * aLong ≤ exteriorRate ∧ 3 * aLong ≤ κprincipal ∧
      aLong ≤ κres ∧ Real.rpow 2 (1 / 4 : ℝ) * aLong ≤ κres := by
  let rateFloor := min (min (min exteriorRate κprincipal) κShell) κres
  let κrateCap := rateFloor /
    (3 * Real.rpow 2 (3 / 4 : ℝ) * Dlong)
  have hRateFloor : 0 < rateFloor :=
    lt_min (lt_min (lt_min hExterior hPrincipal) hκShell) hκres
  have hκrateCap : 0 < κrateCap := by
    dsimp only [κrateCap]
    exact div_pos hRateFloor
      (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hDlong)
  let κwork := min κworkBase κrateCap
  have hκwork : 0 < κwork := lt_min hκworkBase hκrateCap
  have hWorkBase : κwork ≤ κworkBase := min_le_left ..
  have hWorkRateCap : κwork ≤ κrateCap := min_le_right ..
  let aLong := Dlong * κwork / 2
  let pRes := Real.rpow 2 (3 / 4 : ℝ)
  have hpRes : 0 < pRes := Real.rpow_pos_of_pos (by norm_num) _
  have hpResOne : 1 ≤ pRes := Real.one_le_rpow (by norm_num) (by norm_num)
  have hDwork : 3 * Dlong * κwork ≤ rateFloor := by
    calc
      3 * Dlong * κwork ≤ 3 * Dlong * κrateCap :=
        mul_le_mul_of_nonneg_left hWorkRateCap (by positivity)
      _ = rateFloor / pRes := by
        dsimp only [κrateCap, pRes]
        field_simp
      _ ≤ rateFloor := div_le_self hRateFloor.le hpResOne
  have hDworkRes : Dlong * κwork ≤ κres := by
    have h := hDwork.trans (min_le_right _ _ : rateFloor ≤ κres)
    linarith only [h, mul_nonneg hDlong.le hκwork.le]
  have hLongRate : 3 * aLong ≤ rateFloor := by
    dsimp only [aLong]
    linarith only [hDwork, mul_nonneg hDlong.le hκwork.le]
  have hLongExt : 3 * aLong ≤ exteriorRate :=
    ((hLongRate.trans (min_le_left ..)).trans (min_le_left ..)).trans (min_le_left ..)
  have hLongShell : 3 * aLong ≤ κprincipal :=
    ((hLongRate.trans (min_le_left ..)).trans (min_le_left ..)).trans (min_le_right ..)
  have haLongRes : aLong ≤ κres := by
    dsimp only [aLong]
    nlinarith only [hDworkRes, hκres.le]
  have hpResQuarter : Real.rpow 2 (1 / 4 : ℝ) ≤ 2 := by
    calc
      Real.rpow 2 (1 / 4 : ℝ) ≤ Real.rpow 2 1 :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hFastRes : Real.rpow 2 (1 / 4 : ℝ) * aLong ≤ κres := by
    calc
      _ ≤ 2 * aLong := mul_le_mul_of_nonneg_right hpResQuarter (by positivity)
      _ = Dlong * κwork := by dsimp only [aLong]; ring
      _ ≤ κres := hDworkRes
  exact ⟨κwork, hκwork, hWorkBase, hLongExt, hLongShell, haLongRes, hFastRes⟩

private theorem s8FiniteAt_of_preparedNorm (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) {κ ρ κwork ρwork M : ℝ}
    (hκ : κ ≤ κwork) (hρ : 0 ≤ ρ) (hρwork : ρ ≤ ρwork)
    (hNorm : (PhysicalT2BulkHistory.input A V 0).normAt κwork ρwork
      (infraredScale (physicalNativeShellChart A).shell 0) ≤ ENNReal.ofReal M) :
    (PhysicalT2BulkHistory.input A V 0).FiniteAt κ ρ
      (infraredScale (physicalNativeShellChart A).shell 0) := by
  have hs₀ : 0 ≤ infraredScale (physicalNativeShellChart A).shell 0 :=
    (div_pos (physicalNativeShellChart A).shell.dStar.property (by positivity)).le
  let input := PhysicalT2BulkHistory.input A V 0
  exact ((input.normAt_le_of_spatialWeight_le hs₀ hκ).trans
    ((input.normAt_le_of_degreeWeight_le hs₀ hρ hρwork).trans hNorm)).trans_lt ENNReal.ofReal_lt_top

private theorem s8IncomingHistoryControls
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) {κ ρ ci cg cP η ε ηField : ℝ}
    (hη : η ≤ ηField) (hηField : ηField ≤ 1/4)
    (shell : ∀ j, IncomingBudget A V (fun _ => 0) κ ρ ci cg η ε j →
      BulkShellControlAt A V κ ci cg cP j)
    (hGaussian : ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (j : ℕ),
      (∀ k, ‖((PhysicalT2BulkHistory.state A V (j+1)).1 k).2‖ ≤ 1/4) →
      ∀ selected, (physicalKernelGrid G A).IsPhysicalT2Nearest selected →
        GaussianAt G A V selected j) :
    IncomingHistoryControls A V (fun _ => 0) κ ρ ci cg cP η ε := by
  refine ⟨shell, ?_, nativeSeed_zeroSourceInput_covariant A V⟩
  intro T G selected j hSelected hIn
  apply hGaussian G j ?_ selected hSelected
  intro k
  refine Fin.lastCases ?_ (fun t => ?_) k
  · have hDiv := (shell j hIn).2.2.2
    change ‖1 + KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1 - 1‖ ≤ 1/96 at hDiv
    rw [add_sub_cancel_left] at hDiv
    exact hDiv.trans (by norm_num)
  · change ‖(((physicalKernelChart A false).referenceAdvance (physicalT2ReferenceScalar A)
        (PhysicalT2BulkHistory.state A V j)).1 t.castSucc).2‖ ≤ 1/4
    rw [KernelChart.referenceAdvance_castSucc]
    exact ((hIn.1 t).1.trans hη).trans hηField

private theorem s8MatchedNormBounds
    {C δ Bseed Ctrim ρ η ci cg Cinput d : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hBseed : 0 ≤ Bseed)
    (hTrim : 0 ≤ Ctrim) (hci : 0 < ci) (hcg : 0 < cg) (hInput : 0 < Cinput)
    (hd : 0 ≤ d) (hFlowδ : d ≤ δ)
    (hSmallδ : δ ≤ cg / (ci * (Cinput * Bseed))) (hBseedPos : 0 < Bseed)
    (hRatioδ : δ ≤ min 1 (η/(C+1))) :
    C*d^2 ≤ η ∧ (ci/cg)*(Cinput*(Bseed*δ)) ≤ 1 ∧
      2*(C*d) ≤ (1+Bseed+2*C)*δ ∧ Bseed ≤ 1+Bseed+2*C ∧
      (6*ρ^2+ρ^4)*(2*C) ≤ 1+Ctrim*Bseed+(6*ρ^2+ρ^4)*(2*C) ∧
      Ctrim*Bseed ≤ 1+Ctrim*Bseed+(6*ρ^2+ρ^4)*(2*C) := by
  have hRatio : C*d^2 ≤ η := calc
    _ ≤ C*δ^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hFlowδ 2) hC
    _ ≤ (C+1)*δ := by
      have hδ₁ := hRatioδ.trans (min_le_left ..)
      have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ.le hδ₁) hC
      nlinarith only [h, hδ]
    _ ≤ η := (le_div_iff₀' (by positivity : 0 < C+1)).mp (hRatioδ.trans (min_le_right ..))
  have hSmall : (ci/cg)*(Cinput*(Bseed*δ)) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < ci*(Cinput*Bseed) by positivity)).mp hSmallδ
    rw [div_mul_eq_mul_div, div_le_iff₀ hcg, one_mul]
    convert h using 1
    ring
  refine ⟨hRatio, hSmall, ?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hFlowδ (show 0 ≤ 2*C by positivity)
    nlinarith only [h, mul_nonneg hBseed hδ.le, hδ]
  · linarith only [hC]
  · linarith only [mul_nonneg hTrim hBseed]
  · linarith only [show 0 ≤ (6*ρ^2+ρ^4)*(2*C) by positivity]

/-- Scale and exact-zero guards for constructing the receiving frame on the
selected packet, together with the cap for the signed derivative limits. -/
structure S8SelectedReceiverGuards (S : S8Selection F W) (pressure : Pos) : Prop where
  frameCap : S.s.val ≤ Classical.choose (physicalT3_nativeFrame_uniform_on_member_of_separation
    S.support.val S.H.val S.support.property S.H.property)
  signedCap : S.s.val ≤ Classical.choose
    (@physicalT3_uvFieldWindow_derivativeSignedLimits_on_member lastMode_commonF54SamplingKernel
      S.ε S.support.val pressure.val S.H.val S.support.property pressure.property S.H.property)
  exactScale : ∀ i, S.s.val ≤ dressedDispersionFamilyExactZeroScale (S.P.fast i).source
  exactParameter : ∀ i, S.b ≤ dressedDispersionFamilyExactZeroScale (S.P.fast i).source
  scale_le_one : S.s.val ≤ 1
  degree_le : S.ρ ≤ S.ε.val⁻¹
  correctionShell : ∃ Ci Cg Cp : ℝ,
    0 < Ci ∧ 0 < Cg ∧ 16 * Real.sqrt Cg ≤ S.ρ ∧
    ∀ (i : W.weights) (y : DressedSourceParameter S.s.val S.b),
      let O := S.P.O i y
      let r := infraredScale O.shell 0
      let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
      Nonempty (JetKernelTreeShellControl g S.κ.val r Ci Cg) ∧
      ∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight S.κ.val r (u.2-v.2) ≤
        Cp * r ^ (1 + (u.1.2.order + v.1.2.order))
  spatialMargin : 2 * S.κ.val * Real.sqrt S.s.val < S.A.val
  absoluteOutput : ∃ a : Pos, a.val ≤ S.A.val ∧ 2 * S.κ.val * Real.sqrt S.s.val < a.val ∧
    ∀ d > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
        (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
        (coefficientRgSlopeMemSlice F.range ξ.property β))
      ∀ n (root : Fin (2*n)),
        (∑' j : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q S.P.packingSize
            (S.P.packing i) (S.P.K i) y 1 S.markDegree.val (firstTreeWindowSite sites n) j)
            (firstTreeWindowOutput sites n) a.val root) ≤ ENNReal.ofReal d
  markedBudget : ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
      (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
        (coefficientRgSlopeMemSlice F.range ξ.property β))
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
        (S.P.packing i) sites y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β)

/-- Select the S-8 chart and native member together with the receiver, inverse and line
reserves and the physical entry. Both chart exponents come from the same working exponent. -/
theorem s8Selection_exists_equalChartHalves_withNativeComparison
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val)
    (principalShellRate : Pos → Pos)
    (principalScaleCap : Pos → Pos → Pos → Pos → Pos) :
    ∃ (S : S8Selection F W) (space selectedCap : Pos) (κres aLong pr extBound c₁ : ℝ),
      ∃ (hPr : 0 < pr) (hExt : 0 < extBound),
      S.s.val ≤ selectedCap.val ∧
      (∀ hρ : 0 < S.ρ, selectedCap.val ≤
        (principalScaleCap S.support ⟨extBound, hExt⟩ ⟨pr, hPr⟩ ⟨S.ρ, hρ⟩).val) ∧
      0 < aLong ∧ 3 * aLong ≤ (principalShellRate S.support).val ∧
      3 * aLong ≤ S.floorRate.val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ aLong / 2 ∧
      aLong / (2 * Real.sqrt (24 * H.val)) = (aLong / 2) * Real.sqrt (1 / (24 * H.val)) ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * pr / 32) * F.D.c₀ ∧
      S.H = H ∧ S.κ = space ∧ (∀ Nseed, S8PhysicalEntry S Nseed) ∧
      (∀ Nseed : ℕ, exitCapAtWindow S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd S.planeRate S.planeBudget) ∧
      aLong = (8 * Real.sqrt 3 * H.val) * S.κ.val ∧
      0 < κres ∧ aLong ≤ κres ∧ Real.rpow 2 (1 / 4 : ℝ) * aLong ≤ κres ∧
      0 < c₁ ∧
      S.b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁) ∧
      S.P.C.externalMass ≤ extBound ∧ S.floorRate.val * Real.sqrt S.s.val ≤ S.A.val ∧
      (∀ i : W.weights, pr ≤ freeDimerPressure i.val ∧
        S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.rowExponent ∧
        3 * aLong * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        aLong * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
      pr / 16 + 2 * ((2 * Real.sqrt (S.s.val / 2) * (4 * extBound)) * (4 * Real.exp 4)) +
        2 * (pr / 32) ≤ pr / 4 ∧
      (∀ (i : W.weights) (_z : DressedSourceParameter S.s.val S.b) T twist,
        uvExternalL1 T (S.P.cut i) twist *
          uvReceivingColumnConst c₁ S.s.val (6 * S.b * S.s.val) (12 * S.b * S.s.val) ≤
          4 * extBound) ∧
      (∃ M κline Ci Cg : ℝ, 0 ≤ M ∧ 0 < κline ∧ 0 < Ci ∧ 0 < Cg ∧
        ∀ (i : W.weights) (z : DressedSourceParameter S.s.val S.b),
          VacuumPlanarMemberInverseReserves (sourceFastSetup (S.P.fast i) z) (S.P.O i z) M ∧
          Nonempty (JetKernelTreeShellControl
            (sourceRGShellPairing (S.P.O i z) (vacuumPlanarSectionDiagonal (S.P.O i z) 0))
            (min κline S.floorRate.val) S.s.val Ci Cg) ∧
          Summable (fun x : ℤ × ℤ =>
            firstIntegrationSpatialWeight
              (((min κline S.floorRate.val) / Real.sqrt (Real.sqrt 2)) *
                Real.sqrt (S.s.val / 2)) x * ‖dressedSourceFastSpatialMatrixElement (S.P.fast i) z x‖) ∧
          ‖(sourceFastSetup (S.P.fast i) z).y‖ ≤ S.s.val ∧
          4 * (Ci * 4 ^ jetMaxOrder) * S.s.val ≤ 1 / 2) ∧
      ∃ (Bmark qmark : ℝ), 0 < Bmark ∧ Bmark ≤ S.Cd.val ∧
        S.cd.val ≤ qmark ∧ qmark ≤ S.cm.val ∧
        (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
          (i : W.weights) (sites : ℕ ≃ HexCoord),
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
            (coefficientRgSlopeMemSlice F.range ξ.property β))
          ∃ y : DressedSourceParameter S.s.val S.b,
            ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
            firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
              (S.P.packing i) sites y) S.A S.markDegree 0 < ⊤) ∧
        ((∃ lo I c₁ cΓ : ℝ, 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
          S8SelectedNativeComparison S lo I c₁ cΓ) ∧
        (∃ C > 0, S8SelectedCausalMatch S C)) ∧
        S8SelectedReceiverGuards S ⟨pr, hPr⟩ := by
  rcases H with ⟨H, hH⟩
  obtain ⟨support, exteriorRate, extBound, hSupport, hExterior, hExtBound, hSelect⟩ :=
    generalFamilyVacuumPacketOneMemberWithExponents_of_externalInputs
      F hF W hexistence hparity hbulk
  obtain ⟨pr, hpr, hprW⟩ := freeDimerPressure_uniform_lowerBound W
  have hpressure : ∀ i : W.weights, pr ≤ freeDimerPressure i.val :=
    fun i => hprW i.val i.property
  obtain ⟨lo, hlo, κVac, I, c₁, cΓ, hκVac, hI, hc₁, hcΓ, hProvider⟩ :=
    physicalT3_nativeZeroSource_on_member_of_uvSeed_and_planarBounds
      F.D hexistence hparity W support H hSupport hH hShape
  let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
  obtain ⟨capReceive, hCapReceive, hReceive⟩ :=
    physicalT3_nativePreparedUVSeed_on_member_of_coordinateWindows 𝓕 F.D
      hexistence hparity W hSupport hH hlo
  obtain ⟨capVac, hCapVac, hProvider⟩ := hProvider
  obtain ⟨capUV, κUV, _, cΓUV, hCapUV, hκUV, _, hcΓUV, hCold⟩ :=
    physicalT3_nativePlanarSeed_of_matchedParameter W support hSupport
  obtain ⟨κInd, hκInd, hNorm⟩ := physicalT3_nativePreparedNorm_of_matchedSeed_and_baseBudget
  obtain ⟨capShell, ηShell, κShell, ci, cg, cP, hCapShell, hηShell, hκShell, hci, hcg, hcP,
    hShell⟩ := runningShellControls_of_history_on_member support hSupport
  obtain ⟨capRes, κres, CintRes, CgramRes, CpointRes, CintRes', CgramRes', CpointRes',
    hcapRes, hκres, hCintRes, hCgramRes, hCpointRes, hCintRes', hCgramRes', hCpointRes',
    hSupportShell⟩ :=
    vacuumPlanar_selectedShells_of_supportBound support hSupport
  obtain ⟨κ₁, hκ₁, hChart⟩ :=
    uvPlaneChartMassAt_exists_of_selector_with_scaleRatio
      F.D hexistence hparity W support hSupport
  let cPl := min (exteriorRate/2) (κ₁/4)
  have hcPl : 0 < cPl := lt_min (by positivity) (by positivity)
  obtain ⟨capField, ηField, εHist, hCapField, hηField, hηFieldSmall, hεHist, hField⟩ :=
    fieldUnitsAt_of_member support hSupport
  obtain ⟨capGaussian, hCapGaussian, hGaussian⟩ := gaussianAt_of_caps support hSupport
  obtain ⟨κBase, hκBase, hBase⟩ := physicalT3_nativeIncomingBase_of_matchedSeed ci cg hci hcg
  let κwork0 := min (min (min κVac κInd) (min κBase (κShell/2))) (min (κUV/4) (exteriorRate/16))
  have hκwork0 : 0 < κwork0 := lt_min (lt_min (lt_min hκVac hκInd)
    (lt_min hκBase (by positivity))) (lt_min (by positivity) (by positivity))
  obtain ⟨capCorr, κCorr, CiCorr, CgCorr, CpCorr, _, _, _, hCapCorr, hκCorr, hCiCorr,
    hCgCorr, _, _, _, _, hCorr⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hSupport
  let κworkBase := min κwork0 (min (κ₁/2) κCorr)
  have hκworkBase : 0 < κworkBase := lt_min hκwork0 (lt_min (by positivity) hκCorr)
  let Dlong := 8 * Real.sqrt 3 * H
  have hDlong : 0 < Dlong := by dsimp only [Dlong]; positivity
  let sp : Pos := ⟨support, hSupport⟩
  let κprincipal := (principalShellRate sp).val
  obtain ⟨κwork, hκwork, hWorkBase, hLongExt, hLongShell, haLongRes, hFastRes⟩ :=
    s8SpatialWeightForLongPrincipal hκworkBase hDlong hExterior
      (principalShellRate sp).property hκShell hκres
  let aLong := Dlong * κwork / 2
  have hWork0 : κwork ≤ κwork0 := hWorkBase.trans (min_le_left ..)
  have hWork₁ : κwork ≤ κ₁/2 := (hWorkBase.trans (min_le_right ..)).trans (min_le_left ..)
  have hWorkCore : κwork ≤ min (min κVac κInd) (min κBase (κShell/2)) :=
    hWork0.trans (min_le_left ..)
  have hWorkInd : κwork ≤ κInd := (hWorkCore.trans (min_le_left ..)).trans (min_le_right ..)
  have hWorkExterior : κwork ≤ exteriorRate/16 :=
    hWork0.trans ((min_le_right ..).trans (min_le_right ..))
  let κ := κwork/2
  let space := κwork/2
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hSpace : 0 < space := hκ
  have hWork : κ+space = κwork := by dsimp only [κ, space]; ring

  obtain ⟨cR, hcR, hNorm⟩ := hNorm κwork hκwork hWorkInd
  let Ltrim := 4*cR*jetKernelOneStepSelfConstant
  have hLtrim : 0 ≤ Ltrim := mul_nonneg (by positivity) jetKernelOneStepSelfConstant_nonneg
  let ρ := 2 + 16*Real.sqrt cΓ + 50*Real.sqrt cGram +
    16*(1+Ltrim)*Real.sqrt cg + 16*Real.sqrt cΓUV + 16*Real.sqrt CgCorr
  have hρ : 2 ≤ ρ := by
    dsimp only [ρ]
    linarith only [Real.sqrt_nonneg CgCorr, Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV,
      mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
  let ρwork := (5/4)*ρ
  let rateArg : {x : ℝ // 0 < x} := ⟨exteriorRate, hExterior⟩
  have hN4 : ∀ (sp rt : {x : ℝ // 0 < x}), ∃ S bCap degree₄ C₀ : ℝ,
      0 < S ∧ 0 < bCap ∧ 0 < degree₄ ∧ 0 < C₀ ∧ _ := fun sp rt =>
    physicalPacketFour_nativeMatchedEndpoint_on_markedMember F W hexistence hparity
      sp.val sp.property rt.val rt.property
      (physicalPacketFour_trajectoryComparison_of_proposition10 sp.val sp.property hPrinted)
      hBrouwer
  choose packetScale packetB packetDegree packetC₀ hPacketScale hPacketB hPacketDegree
    hPacketC₀ hPacketMember using hN4
  let selectorDegree : ℝ := 2
  have hρwork : 0 < ρwork := by dsimp only [ρwork]; linarith only [hρ]
  let degree := max selectorDegree (packetDegree ⟨support, hSupport⟩ rateArg)
  let ε : ConditionalRGDegreeParameter :=
    ⟨(max (2*ρwork) degree + 1)⁻¹, by positivity,
      inv_lt_one_of_one_lt₀ (by linarith only [hρwork, le_max_left (2*ρwork) degree])⟩
  have hSelectorDegreeBound : selectorDegree ≤ ε.val⁻¹ := by
    have hd : selectorDegree ≤ degree := le_trans (le_max_left ..) (le_rfl)
    simp only [ε, inv_inv]; linarith [le_max_right (2*ρwork) degree, hd]
  have hPacketDegreeBound : packetDegree ⟨support, hSupport⟩ rateArg ≤ ε.val⁻¹ := by
    have hd : packetDegree ⟨support, hSupport⟩ rateArg ≤ degree := le_trans (le_max_right ..) (le_rfl)
    simp only [ε, inv_inv]; linarith [le_max_right (2*ρwork) degree, hd]
  let capCore := min (min capVac capUV) (min capShell (min capField capGaussian))
  let frameSpec := physicalT3_nativeFrame_uniform_on_member_of_separation support H hSupport hH
  let signedSpec := @physicalT3_uvFieldWindow_derivativeSignedLimits_on_member
    lastMode_commonF54SamplingKernel ε support pr H hSupport hpr hH
  let capOutput := (min 1 (pr / 96) / exteriorRate)^2
  have hCapOutput : 0 < capOutput := pow_pos (div_pos (lt_min one_pos (by positivity)) hExterior) _
  let capReceiving := min (min capReceive (Classical.choose frameSpec))
    (min (Classical.choose signedSpec) (min capCorr (min 1 capOutput)))
  have hCapReceiving : 0 < capReceiving := lt_min
    (lt_min hCapReceive (Classical.choose_spec frameSpec).1)
    (lt_min (Classical.choose_spec signedSpec).1 (lt_min hCapCorr (lt_min one_pos hCapOutput)))
  let nativeSpec := physicalTorusUVNativeBudgets_of_supportBound support hSupport
  let jetSpec := physicalTorusUVJetFactors_of_supportBound support hSupport
  let capLongNative := min (Classical.choose nativeSpec) (Classical.choose jetSpec)
  have hCapLongNative : 0 < capLongNative :=
    lt_min (Classical.choose_spec nativeSpec).1 (Classical.choose_spec jetSpec).1
  let capNative := min (min capCore capReceiving) capLongNative
  have hCapCore : 0 < capCore :=
    lt_min (lt_min hCapVac hCapUV) (lt_min hCapShell (lt_min hCapField hCapGaussian))
  have hRoot : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hcPlRate : κwork * Real.sqrt 2 + cPl ≤ exteriorRate := by
    have h1 := mul_le_mul_of_nonneg_left hRoot hκwork.le
    have h2 : cPl ≤ exteriorRate/2 := min_le_left ..
    nlinarith only [h1, h2, hWorkExterior, hExterior]
  have hcPlOut : κwork + 2 * cPl ≤ κ₁ := by
    have h2 : cPl ≤ κ₁/4 := min_le_right ..
    linarith only [h2, hWork₁]
  obtain ⟨capMem, hCapMem, hMem⟩ := hChart (p := pr) (rate := exteriorRate)
    (extBound := extBound) (ρ := ρ) (κ := κwork) (c := cPl) hpr (by linarith only [hρ])
    hκwork.le hcPl.le hcPlRate hcPlOut hpressure
  let capFor := uvSectionS8JointMemberScaleInverseCap ⟨support, hSupport⟩ rateArg
  obtain ⟨capLine, κline, Ci, Cg, hCapLine, hκline, hCi, hCg, hLine⟩ :=
    uvPrincipal_shellControl_uniform support hSupport
  obtain ⟨capScale, capB, hReserveCaps⟩ :=
    s8_reserveCaps W support exteriorRate pr extBound c₁ hSupport hExterior hpr hExtBound hc₁ ε
      hCapLine hκline hCi hLine
  have hρpos : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ
  let capPrincipal := principalScaleCap sp ⟨extBound, hExtBound⟩ ⟨pr, hpr⟩ ⟨ρ, hρpos⟩
  let capSelected := min (min (min capFor.val capMem) capNative)
    (min (packetScale sp rateArg) (min capScale.val capPrincipal.val))
  have hCapSelected : 0 < capSelected := lt_min
    (lt_min (lt_min capFor.property hCapMem) (lt_min (lt_min hCapCore hCapReceiving) hCapLongNative))
    (lt_min (hPacketScale sp rateArg) (lt_min capScale.property capPrincipal.property))
  let scaleSelected := min capB.val (packetB ⟨support, hSupport⟩ rateArg)
  have hScaleSelected : 0 < scaleSelected :=
    lt_min capB.property (hPacketB ⟨support, hSupport⟩ rateArg)
  obtain ⟨s, b, P, hs, hbSelected, hMass, hExp, hsZero, hbZero, pressure, a, σ, Bmark, qmark,
      ha, _, _,
      hBmark, hqmark, hMarked⟩ :=
    hSelect ε capSelected scaleSelected hCapSelected hScaleSelected
  have hsNative : s.val ≤ capNative := (hs.trans (min_le_left ..)).trans (min_le_right ..)
  have hsLongNative : s.val ≤ capLongNative := hsNative.trans (min_le_right ..)
  have hsCore : s.val ≤ capCore := (hsNative.trans (min_le_left ..)).trans (min_le_left ..)
  have hsReceiving : s.val ≤ capReceiving := (hsNative.trans (min_le_left ..)).trans (min_le_right ..)
  have hMarkedAll : ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
      (i : W.weights) (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
      let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
        (coefficientRgSlopeMemSlice F.range ξ.property β))
      let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i)
        sites y) a c 0 ≤ ENNReal.ofReal (coefficientRgMovingScale Bmark qmark β) := by
    filter_upwards [hMarked] with β hMarkedβ
    intro hβ ξ i y sites Q c
    obtain ⟨hβ', hMarkedβ⟩ := hMarkedβ
    have hMark := (hMarkedβ ξ i y sites).1 0 (by positivity)
    have hOrder : Weak51.uvPlaneExitPressureOrder = s8EntryOccurrenceOrder := rfl
    rw [hOrder] at hMark
    simpa only [Q, c, coefficientRgMovingScale, NNReal.coe_zero, add_zero] using hMark
  have hsFor : s.val ≤ capFor.val :=
    ((hs.trans (min_le_left ..)).trans (min_le_left ..)).trans (min_le_left ..)
  have hsMem : s.val ≤ capMem :=
    ((hs.trans (min_le_left ..)).trans (min_le_left ..)).trans (min_le_right ..)
  have hsPacket : s.val ≤ packetScale ⟨support, hSupport⟩ rateArg :=
    (hs.trans (min_le_right ..)).trans (min_le_left ..)
  have hbPacket : b ≤ packetB ⟨support, hSupport⟩ rateArg :=
    hbSelected.trans (min_le_right ..)
  obtain ⟨hbOne, hbReceiver, hReserve, hA, hAnalyticReserves⟩ := hReserveCaps P
    (((hs.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..))
    (hbSelected.trans (min_le_left ..)) hMass hExp
  obtain ⟨t, aE, cm, ht, haE, hcm, hChartRadius, hAt⟩ := hMem P hsMem hMass hExp
  obtain ⟨K₄, M₄, hK₄, hM₄, hMatch⟩ :=
    hPacketMember ⟨support, hSupport⟩ rateArg s b P hsPacket hbPacket ε pressure a
      hPacketDegreeBound ha Bmark qmark hBmark hqmark hMarkedAll
  have hHalf : ε.val ≤ 1 / 2 := by
    have hd : (2 : ℝ) ≤ ε.val⁻¹ := hSelectorDegreeBound
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) ε.property.1] at hd
    simpa only [one_div] using hd
  let Cd : Pos := ⟨K₄ * Bmark, by positivity⟩
  let cdCut := min F.D.c₀ ((3 * pr / 32) * F.D.c₀)
  have hcdCut : 0 < cdCut := lt_min F.D.c₀_pos (by positivity [F.D.c₀_pos])
  let cd : Pos := ⟨min (min qmark cm) cdCut, lt_min (lt_min hqmark hcm) hcdCut⟩
  have hcdMark : cd.val ≤ qmark := (min_le_left ..).trans (min_le_left ..)
  have hcdChart : cd.val ≤ cm := (min_le_left ..).trans (min_le_right ..)
  have hcdCutLe : cd.val ≤ cdCut := min_le_right ..
  let S : S8Selection F W :=
    { support := ⟨support, hSupport⟩
      floorRate := rateArg
      s := s
      κ := ⟨κ, hκ⟩
      decay := ⟨cPl, hcPl⟩
      radius := ⟨t, ht⟩
      amp := ⟨aE, haE⟩
      cm := ⟨cm, hcm⟩
      A := a
      H := ⟨H, hH⟩
      Cd := Cd
      cd := cd
      ρ := ρ
      b := b
      Y := M₄
      P := P
      ε := ε
      pressure := pressure
      half := hHalf
      scaleCap := hsFor
      longNativeChartCaps := ⟨hsLongNative.trans (min_le_left ..), hsLongNative.trans (min_le_right ..)⟩
      star := hbOne
      rho := hρ
      shape := hShape
      cdCap := hcdChart
      yNonneg := hM₄
      ratio := hChartRadius
      chart := fun hC hc hcm' hY => by
        change UVPlaneChartMassAt F.D P (κ + space) cPl ρ t aE _ _ _
        rw [hWork]
        exact hAt hC hc hcm' hY }
  have hMarkedScaled : ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
        (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
        let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β))
        firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
          (P.packing i) sites y) a S.markDegree 0 ≤
            ENNReal.ofReal (coefficientRgMovingScale Cd cd β) := by
    filter_upwards [hMarkedAll, eventually_ge_atTop (0 : ℝ)] with β hMark hβ₀
    intro hβ ξ i y sites Q
    have hCdLe : Bmark ≤ Cd.val := le_mul_of_one_le_left hBmark.le hK₄
    refine (hMark hβ ξ i y sites).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [coefficientRgMovingScale]
    have hPower : 0 ≤ Real.rpow β (2/5) := Real.rpow_nonneg hβ₀ _
    exact mul_le_mul hCdLe (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hcdMark hPower])) (Real.exp_pos _).le Cd.property.le
  have haLongEq : aLong = (8 * Real.sqrt 3 * H) * κ := by
    dsimp only [aLong, Dlong, κ]
    ring
  have hChartRate : κ * Real.sqrt (48 * H ^ 2) ≤ aLong / 2 := by
    have hroot : Real.sqrt (48 * H ^ 2) = 4 * Real.sqrt 3 * H := by
      rw [show (48 : ℝ) * H ^ 2 = 3 * (4 * H) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      ring
    rw [hroot, haLongEq]
    ring_nf
    rfl
  have hRateEq : aLong / (2 * Real.sqrt (24 * H)) =
      (aLong / 2) * Real.sqrt (1 / (24 * H)) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    ring
  refine ⟨S, ⟨space, hSpace⟩, ⟨capSelected, hCapSelected⟩, κres, aLong, pr, extBound, c₁,
    hpr, hExtBound, hs, fun _ => ((min_le_right ..).trans (min_le_right ..)).trans (min_le_right ..),
    (by dsimp only [aLong]; positivity), hLongShell, hLongExt, hChartRate, hRateEq,
    hcdCutLe.trans (min_le_left ..), hcdCutLe.trans (min_le_right ..), rfl, rfl,
    physicalT3_uvSectionS8Mass_of_selectorRows S, s8PlaneExitInput S, haLongEq,
    hκres, haLongRes, hFastRes, hc₁, hbReceiver, hMass, ha, ?_, hReserve, hA,
    (by
      obtain ⟨M, hM, hData⟩ := hAnalyticReserves
      exact ⟨M, κline, Ci, Cg, hM, hκline, hCi, hCg, hData⟩), Bmark, cd.val, hBmark, ?_, le_rfl, hcdChart, ?_, ?_, ?_⟩
  · intro i
    have hLongRow : aLong ≤ exteriorRate := by
      have hpos : 0 ≤ aLong := by dsimp only [aLong]; positivity
      change 3 * aLong ≤ exteriorRate at hLongExt
      linarith only [hLongExt, hpos]
    have hhalf : Real.sqrt (s.val / 2) ≤ Real.sqrt s.val :=
      Real.sqrt_le_sqrt (half_le_self s.property.le)
    exact ⟨hpressure i, (hExp i).1, (hExp i).2,
      (mul_le_mul_of_nonneg_right hLongExt (Real.sqrt_nonneg _)).trans (hExp i).1,
      (mul_le_mul hLongRow hhalf (Real.sqrt_nonneg _) hExterior.le).trans (hExp i).2⟩
  · exact le_mul_of_one_le_left hBmark.le hK₄
  · filter_upwards [hMatch Cd.val cd.val le_rfl cd.property hcdMark] with β hβ
    intro hRange ξ i sites
    obtain ⟨y, hy, hw, _⟩ := hβ hRange ξ i sites
    exact ⟨y, hy, hw⟩
  · refine ⟨⟨lo, I, c₁, cΓ, hlo, hI, hc₁, hcΓ, ?_⟩,
      ⟨packetC₀ sp rateArg, hPacketC₀ sp rateArg, ?_⟩⟩
    · intro Buv rate C r hBuv hRate hC hr
      have hCd : 0 < Cd.val := Cd.property
      have hcd : 0 < cd.val := cd.property
      let η := min ηShell ηField
      have hη : 0 < η := lt_min hηShell hηField
      have hWorkVac : κwork ≤ κVac := (hWorkCore.trans (min_le_left ..)).trans (min_le_left ..)
      have hWorkBase : κwork ≤ κBase := (hWorkCore.trans (min_le_right ..)).trans (min_le_left ..)
      have hWorkShell : κwork ≤ κShell/2 := (hWorkCore.trans (min_le_right ..)).trans (min_le_right ..)
      have hWorkUV : κwork ≤ κUV/4 := (hWork0.trans (min_le_right ..)).trans (min_le_left ..)
      have hsReceive : s.val ≤ capReceive :=
        (hsReceiving.trans (min_le_left ..)).trans (min_le_left ..)
      have hsVac : s.val ≤ capVac := (hsCore.trans (min_le_left ..)).trans (min_le_left ..)
      have hsUV : s.val ≤ capUV := (hsCore.trans (min_le_left ..)).trans (min_le_right ..)
      have hsShell : s.val ≤ capShell := (hsCore.trans (min_le_right ..)).trans (min_le_left ..)
      have hsField : s.val ≤ capField :=
        ((hsCore.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
      have hsGaussian : s.val ≤ capGaussian :=
        ((hsCore.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
      have hVacGram : 16*Real.sqrt cΓ ≤ ρ := by
        dsimp only [ρ]
        linarith only [Real.sqrt_nonneg CgCorr, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV,
          mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
      have hGridGram : 50*Real.sqrt cGram ≤ ρ := by
        dsimp only [ρ]
        linarith only [Real.sqrt_nonneg CgCorr, Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cΓUV,
          mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
      have hρwork : 1 ≤ ρwork := by dsimp only [ρwork]; linarith
      have hρmono : ρ ≤ ρwork := by dsimp only [ρwork]; linarith
      have hGram : 4*(Real.sqrt cg/ρwork) ≤ 1/4 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ρwork)]
        have hReserve : 16*(1+Ltrim)*Real.sqrt cg ≤ ρ := by
          dsimp only [ρ]
          linarith only [Real.sqrt_nonneg CgCorr, Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV]
        have hWeak := mul_nonneg (by positivity : 0 ≤ 16*Ltrim) (Real.sqrt_nonneg cg)
        nlinarith only [hReserve.trans hρmono, hWeak]
      have hGap : (2 : ℝ)^(-(15/16 : ℝ)) + Ltrim*(Real.sqrt cg/ρwork)^2 ≤ 7/8 := by
        have hLinear : (2 : ℝ)^(-(15/16 : ℝ)) ≤ (2 : ℝ)^(-(1/2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        let x := Real.sqrt cg/ρwork
        have hx : 0 ≤ x := by positivity
        have hx₁ : x ≤ 1 := by dsimp only [x]; linarith only [hGram]
        have hLx : Ltrim*x ≤ 1/16 := by
          dsimp only [x]
          rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ρwork)]
          have hReserve : 16*(1+Ltrim)*Real.sqrt cg ≤ ρ := by
            dsimp only [ρ]
            linarith only [Real.sqrt_nonneg CgCorr, Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV]
          nlinarith only [hReserve.trans hρmono, Real.sqrt_nonneg cg]
        have hSquare : Ltrim*x^2 ≤ 1/16 := calc
          _ = (Ltrim*x)*x := by ring
          _ ≤ Ltrim*x*1 := mul_le_mul_of_nonneg_left hx₁ (mul_nonneg hLtrim hx)
          _ ≤ 1/16 := by simpa using hLx
        linarith only [hSquare, hLinear, nativeSeed_baseReserve]
      obtain ⟨cap, Cinput, Ctrim, hCap, hInput, hTrim, hNorm⟩ :=
        hNorm hρwork hci hcg hGram (by simpa only [Ltrim] using hGap)
      obtain ⟨dBase, hdBase, hBase⟩ := hBase κwork hκwork hWorkBase hρwork hη.le hεHist hGram
      have hWideρ : 2*ρwork ≤ ε.val⁻¹ := by simp [ε]; linarith [le_max_left (2*ρwork) degree]
      have hUVGram : 4*(Real.sqrt cΓUV/(2*ρwork)) ≤ 1/4 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*ρwork)]
        have hReserve : 16*Real.sqrt cΓUV ≤ ρ := by
          dsimp only [ρ]
          linarith only [Real.sqrt_nonneg CgCorr, Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram,
            mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
        linarith only [hReserve.trans hρmono, hρwork]
      let κWide := 2*(Real.sqrt 2*κwork)
      have hκWide : 0 < κWide := by dsimp only [κWide]; positivity
      have hκWideLe : κWide ≤ 4*κwork := by
        dsimp only [κWide]
        nlinarith only [mul_le_mul_of_nonneg_right hRoot hκwork.le]
      have hUVSpace : 2*κWide*Real.sqrt s.val < a.val := by
        have h := mul_le_mul_of_nonneg_right hWorkExterior (Real.sqrt_nonneg s.val)
        have hw := mul_le_mul_of_nonneg_right hκWideLe (Real.sqrt_nonneg s.val)
        have hp : 0 < exteriorRate*Real.sqrt s.val := mul_pos hExterior (Real.sqrt_pos.2 s.property)
        nlinarith only [h, hw, ha, hp]
      obtain ⟨Bseed, hSeed, hCold⟩ :=
        hCold P hsUV ε a κWide (2*ρwork) Cd cd M₄ hκWide
          (hκWideLe.trans (by linarith only [hWorkUV])) hUVSpace (by positivity) hWideρ
          (by linarith only [nativeSeed_baseReserve, hUVGram]) hCd hcd hM₄
      let Btrim := 1 + Ctrim*Bseed + (6*ρwork^2+ρwork^4)*(2*C)
      have hBtrim : 0 < Btrim := by dsimp only [Btrim]; positivity
      let M := Bseed + (6*ρwork^2+ρwork^4)*(2*C) + Btrim
      have hM : 0 ≤ M := by dsimp only [M]; positivity
      obtain ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hS, hg, hSL, hCr, hCu, hCq, hK, hL, hProvider⟩ :=
        hProvider P hsVac hsZero hbZero κ ρ space M Buv rate hκ hρ hSpace
          (by rw [hWork]; exact hWorkVac) hM hBuv hRate hVacGram hGridGram Cd cd hCd hcd
      refine ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hS, hg, hSL, hCr, hCu,
        hCq, hK, hL, ?_⟩
      have hReceive := hReceive P hsReceive hκ.le hρpos Buv rate
      let Bbase := 1 + Bseed + 2*C
      have hBbase : 0 < Bbase := by dsimp only [Bbase]; positivity
      have hDecay := firstBulkRate_tendsto_zero Cd cd hcd
      have hShellBudget : κwork ≤ κShell := by linarith only [hWorkShell, hκShell]
      filter_upwards [hProvider, hReceive, hCold, hMarkedScaled,
        hDecay.eventually_le_const (div_pos hCap hBtrim),
        hDecay.eventually_le_const (div_pos (show 0 < (6*ρwork^2+ρwork^4)*εHist by positivity) hBtrim),
        hDecay.eventually_le_const (div_pos hcg (show 0 < ci*(Cinput*Bseed) by positivity)),
        hDecay.eventually_le_const (div_pos hdBase hBbase),
        hDecay.eventually_le_const (lt_min one_pos (div_pos hη (show 0 < C+1 by positivity)))]
        with β hProvider hReceive hCold hMarkedScaled hCapδ hεδ hSmallδ hBaseδ hRatioδ
      intro Fβ hβ Nseed
      have hδ : 0 < coefficientRgMovingScale Cd cd β := mul_pos hCd (Real.exp_pos _)
      obtain ⟨Nuv, hReceive⟩ := hReceive hβ _ hδ
      obtain ⟨N₀, hN₀, hProvider⟩ := hProvider hβ (max Nseed Nuv)
      refine ⟨N₀, (le_max_left ..).trans hN₀, ?_⟩
      intro ξ i y sites hy
      let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
      let Q := Classical.choice (propFermionInputCoefficientSplitting Fβ β hβ ξ.val hξ)
      let δ := coefficientRgMovingScale Cd cd β
      have hColdMark := hMarkedScaled hβ ξ i y sites
      obtain ⟨hw, hWide⟩ := hCold Q i y sites hy hColdMark
      refine ⟨hw, ?_⟩
      intro hMatched hWindows
      unfold S8NativeComparisonAt
      dsimp only
      let A₀ := movingNativeChart (P.O i y)
      let D := physicalNativeShellChart A₀
      let V : JetKernel A₀.shell.p := s8NativeKernel hβ ξ i y sites hw
      let u := PhysicalT2BulkHistory.state A₀ V
      let source : PosWord → Raw := fun _ => 0
      have shell (j : ℕ) (hIn : IncomingBudget A₀ V source κwork ρwork ci cg η εHist j) :
          BulkShellControlAt A₀ V κwork ci cg cP j := by
        have hLines := hShell P hsShell i y V j κwork hκwork.le hShellBudget
          (fun k => (hIn.1 k).1.trans (min_le_left ..))
        have hRows := hField W s b P hsField i y j V
          (fun k => ⟨(hIn.1 k).1.trans (min_le_right ..), (hIn.1 k).2⟩)
        exact ⟨hLines.1, hLines.2, hRows.1, hRows.2⟩
      have hHistory : IncomingHistoryControls A₀ V source κwork ρwork ci cg cP η εHist :=
        s8IncomingHistoryControls A₀ V (min_le_right ..) (by linarith only [hηFieldSmall]) shell
          (fun G j => hGaussian W s b P hsGaussian i y G j V)
      have hShellWide : SourceRGShellBounds D 0 (Real.sqrt 2*κwork) ci cg (PhysicalT2BulkHistory.shells A₀ V 0) :=
        (hShell P hsShell i y V 0 (Real.sqrt 2*κwork) (by positivity)
          (by nlinarith only [mul_le_mul_of_nonneg_right hRoot hκwork.le, hWorkShell])
          (fun _ => by change ‖(0 : ℂ)‖ ≤ ηShell; simpa only [norm_zero] using hηShell.le)).1
      obtain ⟨κFlow, ρFlow, flow, hCausal, hReal, hSame, hBounds, hFlowδ⟩ := hMatched
      obtain ⟨hRatio, hSmall, hBaseLocal, hBaseSeed, hLocalTrim, hSeedTrim⟩ :=
        s8MatchedNormBounds (ρ := ρwork) hC hδ hSeed.le hTrim.le hci hcg hInput
          flow.dBeta_pos.le hFlowδ hSmallδ hSeed hRatioδ
      have hBaseWide := hWide.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBaseSeed hδ.le))
      have hBaseInput : ∀ j ≤ 1, IncomingBudget A₀ V source κwork ρwork ci cg η εHist j :=
        hBase (x := Bbase*δ) (mul_pos hBbase hδ) ((le_div_iff₀' hBbase).mp hBaseδ)
          A₀ V source cP flow hCausal hReal hSame hBounds hr hBaseLocal hRatio hHistory hShellWide
          hBaseWide (fun _ hm typ => nativeSeed_zeroSourceInput_summable A₀ V κwork ρwork _ hm typ)
      have hInput := hNorm hδ hSeed.le hBtrim hC hr
        ((le_div_iff₀' hBtrim).mp hCapδ) ((le_div_iff₀' hBtrim).mp hεδ)
        hLocalTrim hSeedTrim hSmall A₀ V source flow hCausal hReal hSame hBounds hFlowδ hRatio
        hHistory hBaseInput hShellWide hWide
      have hκle : κ ≤ κwork := by dsimp only [κ]; linarith only [hκwork]
      have h₀ := s8FiniteAt_of_preparedNorm A₀ V hκle hρpos.le hρmono (hInput 0)
      apply hProvider ξ.val hξ i y V u (PhysicalT3ReferenceHistory.generated A₀ V)
        (by simpa only [hWork, ρwork] using hInput)
      intro T hT hSize hShapeT G hTwist
      obtain ⟨frame, hf, hyf, hWindows⟩ := hWindows hT ((le_max_left ..).trans hSize) hShapeT G hTwist
      obtain ⟨rUV, plane, row, window, hrUV, hPlane, hLimit, hBal, hRead, hMass⟩ := hWindows h₀
      exact ⟨frame, hf, hyf, hReceive ξ.val hξ Q i y hT ((le_max_right ..).trans hSize)
        hShapeT G hTwist frame hf hyf rUV hrUV V u h₀ plane row window hPlane hLimit hBal hRead hMass⟩
    · filter_upwards [hMatch Cd.val cd.val le_rfl cd.property hcdMark] with β hβ
      intro hRange ξ i sites
      obtain ⟨y, hy, hw, hMatched⟩ := hβ hRange ξ i sites
      exact ⟨y, hw, hy, hMatched⟩

  · refine ⟨(hsReceiving.trans (min_le_left ..)).trans (min_le_right ..),
      (hsReceiving.trans (min_le_right ..)).trans (min_le_left ..), hsZero, hbZero,
      (((hsReceiving.trans (min_le_right ..)).trans (min_le_right ..)).trans
        (min_le_right ..)).trans (min_le_left ..),
      ?_, ?_, ?_, ?_, hMarkedScaled⟩
    · change ρ ≤ ε.val⁻¹
      have hWideρ : 2 * ρwork ≤ ε.val⁻¹ := by simp [ε]; linarith [le_max_left (2 * ρwork) degree]
      exact (show ρ ≤ 2 * ρwork by dsimp only [ρwork]; linarith only [hρ]).trans hWideρ
    · have hκCorrLe : κ ≤ κCorr := by
        have h : κwork ≤ κCorr := (hWorkBase.trans (min_le_right ..)).trans (min_le_right ..)
        dsimp only [κ]
        linarith only [h, hκwork]
      have hsCorr : s.val ≤ capCorr :=
        ((hsReceiving.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
      refine ⟨CiCorr, CgCorr, CpCorr, hCiCorr, hCgCorr, ?_, ?_⟩
      · change 16 * Real.sqrt CgCorr ≤ ρ
        dsimp only [ρ]
        linarith [Real.sqrt_nonneg cΓ, Real.sqrt_nonneg cGram, Real.sqrt_nonneg cΓUV,
          mul_nonneg (by positivity : 0 ≤ 16*(1+Ltrim)) (Real.sqrt_nonneg cg)]
      · intro i y O r g
        obtain ⟨⟨⟨control⟩, hPoint⟩, _⟩ := hCorr i.val (P.fast i) rfl (P.support_eq i).le
          (show (P.fast i).s₀.val ≤ capCorr from hsCorr) y O (P.chart i y)
        refine ⟨⟨control.shrinkSpatialExponent hκ.le hκCorrLe⟩, fun u v => ?_⟩
        exact (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκCorrLe (Real.sqrt_nonneg _)))
          (norm_nonneg _)).trans (hPoint u v)
    · change 2 * κ * Real.sqrt s.val < a.val
      have hsqrt := Real.sqrt_pos.2 s.property
      have hstrict : κwork < exteriorRate := by linarith only [hWorkExterior, hExterior]
      rw [show 2 * κ = κwork by dsimp only [κ]; ring]
      exact (mul_lt_mul_of_pos_right hstrict hsqrt).trans_le ha

    · let pOuter := max pr pressure.floor
      let q := exteriorRate * Real.sqrt s.val
      have hq : 0 < q := mul_pos hExterior (Real.sqrt_pos.2 s.property)
      have hOutputCap : s.val ≤ capOutput :=
        ((((hsReceiving.trans (min_le_right ..)).trans (min_le_right ..)).trans
          (min_le_right ..)).trans (min_le_right ..))
      have hqSmall : q ≤ min 1 (pr / 96) := by
        have hr : 0 ≤ min 1 (pr / 96) / exteriorRate := by positivity
        have ht := (Real.sqrt_le_sqrt hOutputCap).trans_eq (Real.sqrt_sq hr)
        rw [le_div_iff₀ hExterior, mul_comm] at ht
        exact ht
      let aOutput : Pos := ⟨min a.val (q/4), lt_min a.property (by positivity)⟩
      refine ⟨aOutput, min_le_left .., ?_, ?_⟩
      · change 2 * κ * Real.sqrt s.val < min a.val (q/4)
        have hwork : κwork * Real.sqrt s.val ≤ q / 16 := by
          calc
            _ ≤ (exteriorRate / 16) * Real.sqrt s.val :=
              mul_le_mul_of_nonneg_right hWorkExterior (Real.sqrt_nonneg _)
            _ = q / 16 := by dsimp only [q]; ring
        rw [show 2 * κ = κwork by dsimp only [κ]; ring]
        exact lt_min (hwork.trans_lt (by linarith only [ha, hq]))
          (hwork.trans_lt (by linarith only [hq]))
      · intro d hd
        by_cases hNonempty : Nonempty W.weights
        · let E := firstStepFamilyExternalCostConstant P.C (2 * Real.exp 1 * S.markDegree.val)
          have hInputs : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => P.C)
              (fun i => freeDimerPressure (P.K i).weights) S.markDegree.val pOuter
              P.C.scale P.C.ordinaryMass E q P.C.externalMass P.C.rowMass :=
            ⟨⟨by positivity, lt_of_lt_of_le hpr (le_max_left ..), P.C.scale_pos,
              (pressure.margin hNonempty).trans (div_le_div_of_nonneg_right (le_max_right ..) (by norm_num)),
              fun i => max_le (by simpa only [P.weight_eq i] using hpressure i) (pressure.pressure i),
              fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩, S.markDegree.property.le, hq,
              fun i => (hExp i).2, fun i => (hExp i).1, fun _ => le_rfl, fun _ => le_rfl⟩
          have hqOne := hqSmall.trans (min_le_left ..)
          have hqPr := hqSmall.trans (min_le_right ..)
          have hqOuter : q / 2 ≤ pOuter / 48 := by
            have hpOuter : pr ≤ pOuter := le_max_left ..
            linarith only [hqPr, hpOuter, hpr]
          have haOutput : aOutput.val ≤ min (min q 1 / 2) (pOuter / 48) / 2 := by
            rw [min_eq_left hqOne, min_eq_left hqOuter]
            exact (min_le_right _ _).trans_eq (by ring)
          filter_upwards [s8Receiver_outputBounds_of_explicitSpatialRate F.D hexistence hparity P.K
            S.markDegree hInputs aOutput haOutput d hd] with β hOut
          intro hβ ξ i y sites Q
          exact hOut hβ ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β) Q i y
            P.packingSize (P.packing i) sites
        · exact Eventually.of_forall fun _ _ _ i => (hNonempty ⟨i⟩).elim

/-- The shell witnesses in the joint-member scale-cap proof depend only on support.
Choose them before the exterior floor, chart and tuned member are fixed, using the
shell construction in `UVFieldLongPrincipalJointMemberShell`. -/
private theorem s8PrincipalShell_beforeFloor
    (F : Family)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    (hSupport : 0 < support) :
    ∃ κ Ci Cg : ℝ, 0 < κ ∧ 0 < Ci ∧ 0 < Cg ∧
      ∀ {H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius
        planeAmplitude planeBudgetCap : ℝ}, 0 < floorRate → 0 < cd →
      ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
      ∀ᶠ β : ℝ in atTop,
        ∀ (Nseed : ℕ) (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y
          planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap),
        let S := sourceFastSetup (P.fast d.i) d.y
        Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
          κ S.s0.val Ci Cg) ∧
        S.s0.val = s.val ∧ 6 * Fintype.card JetLeg * Ci * ‖S.y‖ ≤ 1 / 2 := by
  let hBase := vacuumPlanar_memberScaleCaps_of_supportBound
    (⟨1/2, by norm_num, by norm_num⟩ : ConditionalRGDegreeParameter) support hSupport 1 one_pos
  let scaleCap := Classical.choose hBase
  rcases Classical.choose_spec hBase with
    ⟨κ, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hCapPos, _, hκ,
      _, _, hCi, hCg, _, _, _, _, _, hShell⟩
  refine ⟨κ, Ci, Cg, hκ, hCi, hCg, ?_⟩
  intro H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius
    planeAmplitude planeBudgetCap hFloor hcd s b P
  let hInverse := vacuumPlanar_memberInverseReserves_of_supportBound support floorRate hSupport hFloor
  let M : ℝ := 6 * Fintype.card JetLeg * Ci
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hExp : Tendsto (fun β : ℝ => Real.exp (-cd * β ^ (2/5 : ℝ))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop hcd)
    simpa only [Function.comp_def, neg_mul] using h
  have hSmall : Tendsto (fun β : ℝ => M * (Y * coefficientRgMovingScale Cd cd β)) atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, Real.rpow_eq_pow, mul_zero] using
      (tendsto_const_nhds (x := M)).mul ((tendsto_const_nhds (x := Y)).mul
        ((tendsto_const_nhds (x := Cd)).mul hExp))
  filter_upwards [(tendsto_order.mp hSmall).2 (1/2) (by norm_num)] with β hSmallβ
  intro Nseed d
  let O := P.O d.i d.y
  let S := sourceFastSetup (P.fast d.i) d.y
  have hScaleCap : s.val ≤ min (scaleCap / 4) (Classical.choose hInverse) := by
    have hc := d.hScaleCap
    simpa only [uvSectionS8JointMemberScaleInverseCap, hBase, hInverse, scaleCap] using hc
  have hsCap : s.val ≤ scaleCap :=
    (hScaleCap.trans (min_le_left _ _)).trans (by linarith)
  have hFastScale : (P.fast d.i).s₀ = s := rfl
  have hSetupScale : S.s0.val = s.val := rfl
  have hSupportEq : firstStepFamilyMovingSupportConstant (P.fast d.i).source = support := by
    change firstStepFamilyMovingSupportConstant
      (kasteleynDressedDispersionSourceWith d.i.val (P.Wt d.i)) = support
    exact P.support_eq d.i
  have hCtrl := (hShell d.i.val (P.fast d.i) rfl hSupportEq.le
    (by rw [hFastScale]; exact hsCap) d.y O (P.chart d.i d.y)).1
  have hShellScale : infraredScale O.shell 0 = S.s0.val := by
    rw [hSetupScale]
    exact (by simpa only [infraredScale, pow_zero, div_one] using
      congrArg Subtype.val ((P.chart d.i d.y).1.trans hFastScale))
  rw [hShellScale, ← vacuumPlanarSpatial_sectionDiagonal_zero] at hCtrl
  refine ⟨hCtrl, hSetupScale, ?_⟩
  calc
    6 * ↑(Fintype.card JetLeg) * Ci * ‖S.y‖ = M * ‖d.y.val‖ := rfl
    _ ≤ M * (Y * coefficientRgMovingScale Cd cd β) := mul_le_mul_of_nonneg_left d.hTuned hM
    _ ≤ 1 / 2 := hSmallβ.le

/-- Assemble the gauged principal budget on the selected member from a
fixed pressure floor and the scalar rate, Gram and arity margins.
The size threshold and total mass coefficient precede temperature,
the selected datum, and the two section windows. This is the scalar-margin construction
in `UVFieldLongPrincipalJointMemberBudget` with the shell witnesses supplied by the caller. -/
private theorem s8LongPrincipal_of_certifiedScalarMargins
    (F : Family) {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : Pos} {b : ℝ} (P : VacuumPacketOneMember W support s b)
    {H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius
      planeAmplitude planeBudgetCap p η a κ ρ rate κShell Ci Cg : ℝ}
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hSupport : 0 < support) (hCi : 0 < Ci) (hCg : 0 < Cg)
    (hH : 0 < H) (hShape : F.D.shapeConstant ≤ H)
    (hCd : 0 < Cd) (hcd : 0 < cd) (hcdt : cd ≤ F.D.c₀) (hcdf : cd ≤ (3*p/32)*F.D.c₀)
    (hp : 0 < p) (hPressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val)
    (hη : 0 < η) (hηp : η ≤ p/16) (ha : 0 < a) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hChartRate : κ * Real.sqrt (48 * H^2) ≤ a/2)
    (hRate : rate ≤ (a/2) * Real.sqrt (1/(24*H)))
    (hShell : ∀ᶠ β : ℝ in atTop,
      ∀ (Nseed : ℕ) (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y
        planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap),
        let S := sourceFastSetup (P.fast d.i) d.y
        Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
          κShell S.s0.val Ci Cg) ∧
        S.s0.val = s.val ∧ 6 * Fintype.card JetLeg * Ci * ‖S.y‖ ≤ 1 / 2)
    (hExt : 3*a*Real.sqrt s.val ≤ P.C.externalExponent)
    (hRow : a*Real.sqrt (s.val/2) ≤ P.C.rowExponent) :
      let loss := 4 * support * s.val / Real.pi
      let e₀ := Fintype.card JetLeg * (Real.sqrt P.C.scale * P.C.externalMass) *
        Real.sqrt (Cg * s.val)
      let e₁ := Fintype.card JetLeg * ((Real.sqrt P.C.scale)⁻¹ * P.C.externalMass) *
        (Real.sqrt (Cg * s.val) * 2)
      let cap := 2 * Fintype.card JetLeg * P.C.externalMass
      3*a ≤ κShell → 4*loss < η → 3*e₀*e₁ ≤ (η/2-loss)*(η/4-loss) →
      (ρ * Real.sqrt (s.val/2) * cap) * (4 * Real.exp 4) ≤ p/16 →
      ∃ (N : ℕ) (budget : ℝ), 0 < budget ∧ ∀ Nseed : ℕ, N ≤ Nseed →
        LongPrincipalInput P
          (Data := fun β => UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y
            planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
          (fun _ d => d.T) (fun _ d => uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum
            (Classical.decPred _)) κ ρ Cd cd rate budget := by
  intro loss e₀ e₁ cap hShellRate hmargin hproduct hArity
  let sc := s.val / 2
  let A := Fintype.card JetLeg
  let K := 4 * Real.exp 4
  let M := (max (P.C.ordinaryMass + e₀) (Real.sqrt 2 + e₁))^2
  let b' := (3/2) * a * Real.sqrt s.val
  let t := ρ * Real.sqrt sc * cap
  let u := p/8
  let v := p/16
  let c := a^2*sc/(2*u)
  let L := K * (2 * (4 * (P.C.rowMass + (A : ℝ)^3 * P.C.externalMass^2 * (Ci / s.val) * 2)))
  let pinCap := 1 + 2 * (cap * Real.exp (a * Real.sqrt sc) *
    ∑' z : Pt, Real.exp (-(b' - 2 * a * Real.sqrt sc) *
      Real.sqrt (firstIntegrationLatticeLength z)))
  have hcap : 0 < cap := by
    have hA : 0 < Fintype.card JetLeg := Fintype.card_pos_iff.mpr ⟨(0, JetMultiIndex.zero)⟩
    dsimp [cap]
    positivity [P.C.externalMass_pos]
  have hs₀ : 0 < s.val := s.property
  have hsc : 0 < sc := half_pos hs₀
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : 0 ≤ L := by dsimp [L, A]; positivity [P.C.rowMass_pos]
  have hPin : 0 < pinCap := by
    dsimp [pinCap]
    exact add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (tsum_nonneg fun _ => Real.exp_nonneg _)))
  have hArity' : u + 2*t*K ≤ p/4 := by
    change t*K ≤ p/16 at hArity
    calc
      _ = p/8 + 2*(t*K) := by dsimp [u]; ring
      _ ≤ _ := by linarith
  obtain ⟨act, N₁, hact, hAct⟩ := uvPrincipalEmpty_rootedActivity_of_fixedSizeFloor F.D
    hexistence hparity (M := M) (t := t) (u := u) hp hη hηp (sq_nonneg (max _ _)) (show 0 ≤ t by dsimp [t]; positivity)
    (show 0 ≤ u by dsimp [u]; positivity) hArity' (c := c) hCd le_rfl hcdt hcdf
  obtain ⟨N₂, hSys⟩ := uvPrincipalPatch_systole_of_shape H hH
  let budget := sc⁻¹^2 * cap⁻¹ * (2 * act * pinCap)
  have hBudget : 0 < budget := by dsimp [budget]; positivity
  refine ⟨max N₁ N₂, budget, hBudget, ?_⟩
  intro Nseed hN
  apply physicalT3_uvSectionS8JointMemberLongPrincipal_of_gaugedOrderDegreeBudgets
    F P hκ hρ ha.le hCd.le hBudget.le hChartRate hRate
  have hv : 0 < v := by dsimp [v]; positivity
  have hDen := uvPrincipal_rootedActivity_denominator_eventually
    (Cd := Cd) (C := act) hcd hv hL
  filter_upwards [hShell, hAct, hDen] with β hShellβ hActβ hDenβ
  intro d
  let D := d.toPhysicalDatum
  have hShapeβ := (F.D.shapeConstant_bound β d.hβ).trans hShape
  have hSize₁ : N₁ ≤ D.T.scale := (le_max_left _ _).trans (hN.trans d.hTScale)
  have hSize₂ : N₂ ≤ D.T.scale := (le_max_right _ _).trans (hN.trans d.hTScale)
  obtain ⟨⟨hControl⟩, _, hsmall⟩ := hShellβ Nseed d
  have hs : (sourceFastSetup (P.fast D.i) D.y).s0.val = s.val := rfl
  obtain ⟨chart, hchart⟩ := hActβ d.hβ D.ξ D.hξ D.Q D.hT hSize₁ D.i.val (hPressure D.i)
  obtain ⟨hdet, hsite⟩ := hchart D.G.twist d.hGridUnit.1 d.hGridUnit.2.1 d.hGridUnit.2.2
  have hSys' := hSys (F.D.slice β) hShapeβ D.hT hSize₂
  obtain ⟨hgap, hExterior, hRecvRate, hLineRate⟩ :=
    uvLongPrincipal_halfScale_receiverRate_of_three_mul_le ha s.property hShellRate hExt
  have hb : 0 ≤ b' := by dsimp [b']; positivity
  have hExtLine : a * Real.sqrt sc ≤ P.C.externalExponent := by
    have h := hgap.le.trans hExterior
    have ha' : 0 ≤ a * Real.sqrt sc := by positivity
    linarith only [h, ha']
  have hLine := uvSectionS8PrincipalMatrix_selectedLine_eventually_of_halfMargin D hControl
    ha.le hCi.le (by rw [hs]; exact hLineRate) hExtLine hRow hsmall hs.symm.le
  have hPatch := uvSectionS8PrincipalMatrix_patchPrice_eventually_of_halfMargin D d.hGridUnit
    chart hSys' hSupport hCg.le hControl (mul_nonneg ha.le (Real.sqrt_nonneg _))
    hLineRate hExtLine hsmall hmargin hproduct
  refine ⟨hShapeβ, ?_⟩
  filter_upwards [hLine, hPatch] with w hwLine hwPatch
  have hLine' (x) := hwLine x
  let L₀ := 4 * (P.C.rowMass + (A : ℝ)^3 * P.C.externalMass^2 * (Ci / s.val) * 2)
  have hL' : ENNReal.ofReal K * (2 * ENNReal.ofReal L₀) = ENNReal.ofReal L := by
    calc
      _ = ENNReal.ofReal K * ENNReal.ofReal (2 * L₀) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ = _ := (ENNReal.ofReal_mul hK).symm
  have hBranch := hDenβ (ENNReal.ofReal L)
    (ENNReal.ofReal (act * coefficientRgMovingScale Cd cd β)) le_rfl le_rfl
  apply uvSectionS8PrincipalGaugedMatrix_jointBudget_of_patchPrices D w D.i.val P.d P.d_pos
    (P.angle D.i) (P.cut_eq D.i) chart hControl hb hExterior
    (by rw [hs]; exact hRecvRate) hsmall (by rw [hs]; exact half_le_self s.property.le)
    hgap hη (show 0 ≤ M by positivity) hv le_rfl ha.le
    (show 0 < u by dsimp [u]; positivity) hρ hact.le hCd.le
    (ENNReal.ofReal (act * coefficientRgMovingScale Cd cd β)) (ENNReal.ofReal L) hdet
  · dsimp [pinCap]
    linarith
  · intro k P' h hh
    exact hwPatch k ⟨h.assign (n := 1) (fun _ => 0), rfl⟩ hh
  · intro x
    exact (hLine' x).trans_eq hL'
  · exact hsite
  · exact le_rfl
  · exact hBranch

/-- Change the torus floor on a certified tuple using the size of its own torus. -/
@[expose] def S8ReceiverTuple.withTorusFloor {Nseed N : ℕ} {β : ℝ}
    (x : S8ReceiverTuple S Nseed β) (hN : N ≤ x.p.T.scale) : S8ReceiverTuple S N β :=
  let p : S8SelectorPoint S N β := { x.p with size := hN }
  ⟨p, x.hw, x.h₀, x.2.2.2⟩

/-- Changing the torus floor preserves the radius at the finite receiving point. -/
theorem S8ReceiverTuple.withTorusFloor_receivingRadius {Nseed N : ℕ} {β : ℝ}
    (x : S8ReceiverTuple S Nseed β) (hN : N ≤ x.p.T.scale) :
    let y := x.withTorusFloor S hN
    y.r y.h₀ = x.r x.h₀ := rfl

/-- Physical entry with the principal and plane caps supplied by the selected member. -/
abbrev S8PhysicalEntryWithPrincipal (Nseed : ℕ) (principalBudget : ℝ≥0)
    (principalRate : Pos) : Prop :=
  ∀ (budgets : Fin 6 → ℝ≥0) (rates : Fin 6 → Pos),
    let B := s8ComponentBudget S (Function.update budgets 2 principalBudget)
    let rates' := Function.update rates 2 principalRate
    let R := s8ComponentRate S rates'
    S8PositiveEvenReadback S Nseed →
    ShortInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 0) (B 0) →
    LongNativeInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 1) (B 1) →
    ExceptionalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 3) (B 3) →
    NativeOmissionInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 4) (B 4) →
    ∀ᶠ β : ℝ in atTop, ∀ x : S8ReceiverTuple S Nseed β,
      PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
        (∑ l, B l) (s8CommonRate S rates').val
        (coefficientRgMovingScale S.Cd S.cd β) (x.comparison S)

private theorem s8PhysicalEntry_with_principal (Nseed : ℕ) (budget : ℝ≥0) (rate : Pos)
    (hPrincipal : LongPrincipalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd rate budget) :
    S8PhysicalEntryWithPrincipal S Nseed budget rate := by
  intro budgets rates _B _rates _R hReadback hShort hLongNative hExceptional hNativeOmission
  refine physicalT3_uvSectionS8Mass_of_selectorRows S Nseed
    (Function.update budgets 2 budget) (Function.update rates 2 rate)
    hReadback hShort hLongNative ?_ hExceptional hNativeOmission ?_
  · simpa [s8ComponentRate, s8ComponentBudget] using hPrincipal
  · have hRate : s8ComponentRate S (Function.update rates 2 rate) 5 = S.planeRate := by
      simp [s8ComponentRate]
    have hBudget : s8ComponentBudget S (Function.update budgets 2 budget) 5 = S.planeBudget := by
      simp [s8ComponentBudget]
    rw [hRate, hBudget]
    exact s8PlaneExitInput S Nseed

/-- Select the equal chart halves with certified principal shell witnesses and assemble the
physical entry at the principal producer's torus floor and every larger floor. -/
theorem s8Selection_exists_equalChartHalves_withLongPrincipalAndNativeComparison
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (space : Pos) (cap κShell Ci Cg a p E η : ℝ)
      (N : ℕ) (budget : ℝ≥0) (rate : Pos),
      S.H = H ∧ S.κ = space ∧ 0 < cap ∧ 0 < κShell ∧ 0 < Ci ∧ 0 < Cg ∧
      0 < p ∧ 0 < E ∧ 0 < η ∧ η ≤ p / 16 ∧
      S.s.val ≤ cap ∧ S.P.C.externalMass ≤ E ∧
      0 < a ∧ a = (8 * Real.sqrt 3 * H.val) * S.κ.val ∧ 3 * a ≤ κShell ∧ 3 * a ≤ S.floorRate.val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ a / 2 ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * p / 32) * F.D.c₀ ∧
      (∀ i : W.weights, p ≤ freeDimerPressure i.val ∧
        3 * a * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        a * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (Nseed : ℕ) (x : S8ReceiverTuple S Nseed β),
        let setup := sourceFastSetup (S.P.fast x.p.i) x.p.y
        Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing (S.P.O x.p.i x.p.y) (vacuumPlanarSectionDiagonal (S.P.O x.p.i x.p.y) 0))
          κShell setup.s0.val Ci Cg) ∧
        setup.s0.val = S.s.val ∧ 6 * Fintype.card JetLeg * Ci * ‖setup.y‖ ≤ 1 / 2) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
        (i : W.weights) (sites : ℕ ≃ HexCoord),
        let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β))
        ∃ y : DressedSourceParameter S.s.val S.b,
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
          firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
            (S.P.packing i) sites y) S.A S.markDegree 0 < ⊤) ∧
      (∀ _ξ : F.K, ∀ᶠ β : ℝ in atTop, ∃ T ∈ (F.D.slice β).tori, N ≤ T.scale) ∧
      0 < budget ∧ rate.val ≤ a / (2 * Real.sqrt (24 * H.val)) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (Nseed : ℕ) (x : S8ReceiverTuple S Nseed β), N ≤ x.p.T.scale →
        PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
          budget rate (coefficientRgMovingScale S.Cd S.cd β) (uvSectionS8Component (x.rows S) 2)) ∧
      (∀ Nseed : ℕ, N ≤ Nseed →
        LongPrincipalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd rate budget ∧
        S8PhysicalEntryWithPrincipal S Nseed budget rate) ∧
      ((∃ lo I c₁ cΓ : ℝ, 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
          S8SelectedNativeComparison S lo I c₁ cΓ) ∧
        (∃ C > 0, S8SelectedCausalMatch S C)) ∧
      (∃ hp : 0 < p, S8SelectedReceiverGuards S ⟨p, hp⟩) := by
  have hWitnesses (sp : Pos) := s8PrincipalShell_beforeFloor F (W := W) sp.property
  choose κShell Ci Cg hκShell hCi hCg hShell using hWitnesses
  have hCaps (sp E p ρ : Pos) :=
    uvLongPrincipal_memberScalarMargins_of_exteriorCap sp.property E.property (hCg sp)
      ρ.property (show 0 < p.val / 16 by positivity [p.property]) p.property
  choose cap hCap hMargins using hCaps
  let shellRate (sp : Pos) : Pos := ⟨κShell sp, hκShell sp⟩
  let scaleCap (sp E p ρ : Pos) : Pos := ⟨cap sp E p ρ, hCap sp E p ρ⟩
  obtain ⟨sel, space, selectedCap, _, a, p, E, _, hp, hE, hs, hsCap, ha, haShell, haExterior,
    hChartRate, hRateEq, hcdt, hcdf, hSelH, hspace, _, _, haNative, _, _, _, _, _, hMass, _, hExp, _, _, _,
    _, _, _, _, _, _, hMarked, hComparison, hReceiverGuards⟩ :=
    s8Selection_exists_equalChartHalves_withNativeComparison F hF W hexistence hparity hbulk hBrouwer hPrinted
      H hShape shellRate scaleCap
  have hρ : 0 < sel.ρ := lt_of_lt_of_le (by norm_num) sel.rho
  let pArg : Pos := ⟨p, hp⟩
  let eArg : Pos := ⟨E, hE⟩
  let ρArg : Pos := ⟨sel.ρ, hρ⟩
  let η := p / 16
  have hη : 0 < η := by dsimp [η]; positivity
  have hscale := hs.trans (hsCap hρ)
  obtain ⟨hLoss, hGram, hArity⟩ := hMargins sel.support eArg pArg ρArg sel.P hMass hscale
  let rate : Pos := ⟨a / (2 * Real.sqrt (24 * H.val)), by positivity [H.property]⟩
  have hShellAt := hShell sel.support (H := sel.H.val) (Cd := sel.Cd.val) (Y := sel.Y)
    (planeExponent := sel.κ.val) (planeSpace := sel.κ.val) (planeDecay := sel.decay.val)
    (planeρ := sel.ρ) (planeRadius := sel.radius.val) (planeAmplitude := sel.amp.val)
    (planeBudgetCap := sel.cm.val) sel.floorRate.property sel.cd.property sel.P
  have hPressure (i : W.weights) := (hExp i).1
  have hExternal (i : W.weights) := (hExp i).2.2.2.1
  have hRow (i : W.weights) := (hExp i).2.2.2.2
  have hBudget : ∃ (N : ℕ) (budget : ℝ), 0 < budget ∧
      LongPrincipalInput sel.P T₈[sel,N] Rows₈[sel,N] sel.κ sel.ρ sel.Cd sel.cd rate budget := by
    by_cases hW : Nonempty W.weights
    · obtain ⟨i⟩ := hW
      obtain ⟨N, budget, hbudget, hPrincipal⟩ :=
        s8LongPrincipal_of_certifiedScalarMargins F sel.P (η := η) (a := a)
          (κ := sel.κ.val) (ρ := sel.ρ) (rate := rate.val) hexistence hparity
          sel.support.property (hCi sel.support) (hCg sel.support)
          sel.H.property (by simpa only [hSelH] using hShape)
          sel.Cd.property sel.cd.property hcdt hcdf
          hp hPressure hη le_rfl ha sel.κ.property.le hρ
          (by simpa only [hSelH] using hChartRate)
          (by simpa only [hSelH] using le_of_eq hRateEq)
          hShellAt (hExternal i) (hRow i) haShell hLoss hGram hArity
      exact ⟨N, budget, hbudget, s8Input_of_jointMember sel N (hPrincipal N le_rfl)⟩
    · exact ⟨0, 1, one_pos, Filter.Eventually.of_forall fun β x => (hW ⟨x.p.i⟩).elim⟩
  obtain ⟨N, budget, hbudget, hAtFloor⟩ := hBudget
  have hAtSize : ∀ᶠ β : ℝ in atTop,
      ∀ (Nseed : ℕ) (x : S8ReceiverTuple sel Nseed β), N ≤ x.p.T.scale →
        PhysicalT3UVSectionS8Mass Γ[x.p.T] sel.κ sel.ρ (sel.s.val / 2) x.p.T.scale
          budget rate (coefficientRgMovingScale sel.Cd sel.cd β)
          (uvSectionS8Component (x.rows sel) 2) := by
    filter_upwards [hAtFloor] with β hβ
    intro Nseed x hSize
    exact hβ (x.withTorusFloor sel hSize)
  refine ⟨sel, space, (scaleCap sel.support eArg pArg ρArg).val,
    κShell sel.support, Ci sel.support, Cg sel.support, a, p, E, η, N, ⟨budget, hbudget.le⟩,
    rate, hSelH, hspace, (scaleCap sel.support eArg pArg ρArg).property,
    hκShell _, hCi _, hCg _, hp, hE, hη, le_rfl, hscale, hMass, ha,
    (by simpa only [hSelH] using haNative), haShell, haExterior, hChartRate, hcdt, hcdf,
    fun i => ⟨hPressure i, hExternal i, hRow i⟩, ?_, hMarked, ?_, hbudget, le_rfl, hAtSize, ?_, hComparison, ⟨hp, hReceiverGuards⟩⟩
  · filter_upwards [hShellAt] with β hβ
    intro Nseed x
    exact hβ Nseed (s8DatumOfTuple sel x)
  · intro ξ
    exact (eventually_exists_torus_ge_scale hF.1 ⟨ξ.val, ξ.property⟩ hF.2.2.2).mono
      (fun _ h => h N)
  · intro Nseed hN
    have hCapN : LongPrincipalInput sel.P T₈[sel,Nseed] Rows₈[sel,Nseed]
        sel.κ sel.ρ sel.Cd sel.cd rate budget := by
      exact hAtSize.mono fun _ h x => h Nseed x (hN.trans x.p.size)
    exact ⟨hCapN, s8PhysicalEntry_with_principal sel Nseed _ rate hCapN⟩

/-- The S-8 selector with its original conclusions. -/
theorem s8Selection_exists_equalChartHalves
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val)
    (principalShellRate : Pos → Pos)
    (principalScaleCap : Pos → Pos → Pos → Pos → Pos) :
    ∃ (S : S8Selection F W) (space selectedCap : Pos) (κres aLong pr extBound c₁ : ℝ),
      ∃ (hPr : 0 < pr) (hExt : 0 < extBound),
      S.s.val ≤ selectedCap.val ∧
      (∀ hρ : 0 < S.ρ, selectedCap.val ≤
        (principalScaleCap S.support ⟨extBound, hExt⟩ ⟨pr, hPr⟩ ⟨S.ρ, hρ⟩).val) ∧
      0 < aLong ∧ 3 * aLong ≤ (principalShellRate S.support).val ∧
      3 * aLong ≤ S.floorRate.val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ aLong / 2 ∧
      aLong / (2 * Real.sqrt (24 * H.val)) = (aLong / 2) * Real.sqrt (1 / (24 * H.val)) ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * pr / 32) * F.D.c₀ ∧
      S.H = H ∧ S.κ = space ∧ (∀ Nseed, S8PhysicalEntry S Nseed) ∧
      (∀ Nseed : ℕ, exitCapAtWindow S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd S.planeRate S.planeBudget) ∧
      aLong = (8 * Real.sqrt 3 * H.val) * S.κ.val ∧
      0 < κres ∧ aLong ≤ κres ∧ Real.rpow 2 (1 / 4 : ℝ) * aLong ≤ κres ∧
      0 < c₁ ∧
      S.b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁) ∧
      S.P.C.externalMass ≤ extBound ∧ S.floorRate.val * Real.sqrt S.s.val ≤ S.A.val ∧
      (∀ i : W.weights, pr ≤ freeDimerPressure i.val ∧
        S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        S.floorRate.val * Real.sqrt S.s.val ≤ S.P.C.rowExponent ∧
        3 * aLong * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        aLong * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
      pr / 16 + 2 * ((2 * Real.sqrt (S.s.val / 2) * (4 * extBound)) * (4 * Real.exp 4)) +
        2 * (pr / 32) ≤ pr / 4 ∧
      (∀ (i : W.weights) (_z : DressedSourceParameter S.s.val S.b) T twist,
        uvExternalL1 T (S.P.cut i) twist *
          uvReceivingColumnConst c₁ S.s.val (6 * S.b * S.s.val) (12 * S.b * S.s.val) ≤
          4 * extBound) ∧
      (∃ M κline Ci Cg : ℝ, 0 ≤ M ∧ 0 < κline ∧ 0 < Ci ∧ 0 < Cg ∧
        ∀ (i : W.weights) (z : DressedSourceParameter S.s.val S.b),
          VacuumPlanarMemberInverseReserves (sourceFastSetup (S.P.fast i) z) (S.P.O i z) M ∧
          Nonempty (JetKernelTreeShellControl
            (sourceRGShellPairing (S.P.O i z) (vacuumPlanarSectionDiagonal (S.P.O i z) 0))
            (min κline S.floorRate.val) S.s.val Ci Cg) ∧
          Summable (fun x : ℤ × ℤ =>
            firstIntegrationSpatialWeight
              (((min κline S.floorRate.val) / Real.sqrt (Real.sqrt 2)) *
                Real.sqrt (S.s.val / 2)) x * ‖dressedSourceFastSpatialMatrixElement (S.P.fast i) z x‖) ∧
          ‖(sourceFastSetup (S.P.fast i) z).y‖ ≤ S.s.val ∧
          4 * (Ci * 4 ^ jetMaxOrder) * S.s.val ≤ 1 / 2) ∧
      ∃ (Bmark qmark : ℝ), 0 < Bmark ∧ Bmark ≤ S.Cd.val ∧
        S.cd.val ≤ qmark ∧ qmark ≤ S.cm.val ∧
        (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
          (i : W.weights) (sites : ℕ ≃ HexCoord),
          let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
            (coefficientRgSlopeMemSlice F.range ξ.property β))
          ∃ y : DressedSourceParameter S.s.val S.b,
            ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
            firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
              (S.P.packing i) sites y) S.A S.markDegree 0 < ⊤) := by
  obtain ⟨S, space, cap, κres, a, pr, E, c₁, hpr, hE, hs, hsCap, ha, haShell, haExterior,
    hChartRate, hRateEq, hcdt, hcdf, hH, hSpace, hEntry, hExit, haEq, hκres, haRes,
    hFastRes, hc₁, hb, hMass, haFloor, hExp, hReserve, hColumn, hAnalytic,
    Bmark, qmark, hBmark, hCd, hcd, hq, hMarked, _, _⟩ :=
    s8Selection_exists_equalChartHalves_withNativeComparison F hF W hexistence hparity hbulk hBrouwer hPrinted
      H hShape principalShellRate principalScaleCap
  exact ⟨S, space, cap, κres, a, pr, E, c₁, hpr, hE, hs, hsCap, ha, haShell, haExterior,
    hChartRate, hRateEq, hcdt, hcdf, hH, hSpace, hEntry, hExit, haEq, hκres, haRes,
    hFastRes, hc₁, hb, hMass, haFloor, hExp, hReserve, hColumn, hAnalytic,
    Bmark, qmark, hBmark, hCd, hcd, hq, hMarked⟩

/-- The S-8 selector with its original conclusions. -/
theorem s8Selection_exists_equalChartHalves_withLongPrincipal
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (space : Pos) (cap κShell Ci Cg a p E η : ℝ)
      (N : ℕ) (budget : ℝ≥0) (rate : Pos),
      S.H = H ∧ S.κ = space ∧ 0 < cap ∧ 0 < κShell ∧ 0 < Ci ∧ 0 < Cg ∧
      0 < p ∧ 0 < E ∧ 0 < η ∧ η ≤ p / 16 ∧
      S.s.val ≤ cap ∧ S.P.C.externalMass ≤ E ∧
      0 < a ∧ a = (8 * Real.sqrt 3 * H.val) * S.κ.val ∧ 3 * a ≤ κShell ∧ 3 * a ≤ S.floorRate.val ∧
      S.κ.val * Real.sqrt (48 * H.val ^ 2) ≤ a / 2 ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * p / 32) * F.D.c₀ ∧
      (∀ i : W.weights, p ≤ freeDimerPressure i.val ∧
        3 * a * Real.sqrt S.s.val ≤ S.P.C.externalExponent ∧
        a * Real.sqrt (S.s.val / 2) ≤ S.P.C.rowExponent) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (Nseed : ℕ) (x : S8ReceiverTuple S Nseed β),
        let setup := sourceFastSetup (S.P.fast x.p.i) x.p.y
        Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing (S.P.O x.p.i x.p.y) (vacuumPlanarSectionDiagonal (S.P.O x.p.i x.p.y) 0))
          κShell setup.s0.val Ci Cg) ∧
        setup.s0.val = S.s.val ∧ 6 * Fintype.card JetLeg * Ci * ‖setup.y‖ ≤ 1 / 2) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
        (i : W.weights) (sites : ℕ ≃ HexCoord),
        let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β))
        ∃ y : DressedSourceParameter S.s.val S.b,
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
          firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
            (S.P.packing i) sites y) S.A S.markDegree 0 < ⊤) ∧
      (∀ _ξ : F.K, ∀ᶠ β : ℝ in atTop, ∃ T ∈ (F.D.slice β).tori, N ≤ T.scale) ∧
      0 < budget ∧ rate.val ≤ a / (2 * Real.sqrt (24 * H.val)) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (Nseed : ℕ) (x : S8ReceiverTuple S Nseed β), N ≤ x.p.T.scale →
        PhysicalT3UVSectionS8Mass Γ[x.p.T] S.κ S.ρ (S.s.val / 2) x.p.T.scale
          budget rate (coefficientRgMovingScale S.Cd S.cd β) (uvSectionS8Component (x.rows S) 2)) ∧
      (∀ Nseed : ℕ, N ≤ Nseed →
        LongPrincipalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd rate budget ∧
        S8PhysicalEntryWithPrincipal S Nseed budget rate) := by
  obtain ⟨S, space, cap, κShell, Ci, Cg, a, p, E, η, N, budget, rate, hH, hspace, hcap,
    hκShell, hCi, hCg, hp, hE, hη, hηp, hscale, hMass, ha, haEq, haShell, haFloor,
    hChart, hcd, hcdp, hPressure, hShell, hMarked, hTori, hBudget, hRate, hAtSize, hEntry, _, _⟩ :=
    s8Selection_exists_equalChartHalves_withLongPrincipalAndNativeComparison F hF W hexistence hparity hbulk hBrouwer hPrinted H hShape
  exact ⟨S, space, cap, κShell, Ci, Cg, a, p, E, η, N, budget, rate, hH, hspace, hcap,
    hκShell, hCi, hCg, hp, hE, hη, hηp, hscale, hMass, ha, haEq, haShell, haFloor,
    hChart, hcd, hcdp, hPressure, hShell, hMarked, hTori, hBudget, hRate, hAtSize, hEntry⟩

end TiltedIsing.Impl.RG.Packet3
