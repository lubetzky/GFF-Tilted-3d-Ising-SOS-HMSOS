-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalSelector
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceProvider
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVReceivingConstCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVGeneralDegreeCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalFastKernelPremises
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalShellUniform
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedFastLineCircle
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsNativeMatchedMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVExternalMass
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.External.HoneycombTorusParitySign
public import TiltedIsing.External.WeightedBulkLocalStatistics
import TiltedIsing.Impl.RG.CriticalFlowProposition10
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceMatchedBase
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourcePlanarSeed
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalShellGram
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOuterRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorAlgebra
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorVacuum
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic

/-! # Selected member with the receiving and general-degree scale caps

This selector fixes the receiver smallness and the all-orders activity reserve before choosing its
member. The same member also carries the inverse-reserve, section-shell and spatial-summability
inputs used by the fast-line producer. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51 PhysicalT3Successor
open TiltedIsing.Impl.Dimers
open scoped ENNReal NNReal Topology

/-- Select a packet member after adding the receiver cap to its parameter cap and the
general-degree Markov reserve to its scale cap. The output includes the receiver product bound and
the exact reserve used at `sc = s/2`. On this member, the inverse reserves, shell control and
spatially weighted fast kernel are available uniformly over the compact weights. -/
theorem physicalT3_nativeZeroSource_on_jointMember_with_uvReceiver_and_reserve_caps
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (H : ℝ) (hH : 0 < H) (hShape : F.D.shapeConstant ≤ H)
    (capFor scaleFor degreeFor :
      {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :
    ∃ (support floorRate extBound pr lo c₁ cΓ : {x : ℝ // 0 < x}),
    ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support.val s b),
      s.val ≤ (capFor support lo floorRate).val ∧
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
          uvReceivingColumnConst c₁.val s.val (6 * b * s.val) (12 * b * s.val) ≤ 4 * extBound.val) ∧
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
          4 * (Ci * 4 ^ jetMaxOrder) * s.val ≤ 1 / 2) := by
  obtain ⟨support, floorRate, extBound, hSupport, hFloor, hExtBound, hSelect⟩ :=
    generalFamilyVacuumPacketOneMemberWithExponents_of_externalInputs
      F hF W hexistence hparity hbulk
  obtain ⟨pr, hpr, _⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨lo, hlo, _, _, c₁, cΓ, _, _, hc₁, hcΓ, _⟩ :=
    physicalT3_nativeZeroSource_on_member_of_uvSeed_and_planarBounds
      F.D hexistence hparity W support H hSupport hH hShape
  let degree := (degreeFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ ⟨floorRate, hFloor⟩).val
  have hdegreePos : 0 < degree :=
    (degreeFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ ⟨floorRate, hFloor⟩).property
  let ε : ConditionalRGDegreeParameter := ⟨(degree + 1)⁻¹, inv_pos.mpr (by linarith), by
    apply inv_lt_one_of_one_lt₀
    linarith [show 0 < degree from (degreeFor ⟨support, hSupport⟩ ⟨lo, hlo⟩
      ⟨floorRate, hFloor⟩).property]
  ⟩
  let receiverCap := 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁)
  have hCard : 0 < (Fintype.card JetMultiIndex : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨JetMultiIndex.zero⟩)
  have hReceiverCap : 0 < receiverCap := by
    dsimp only [receiverCap]
    positivity
  let reserveCap := 2 * ((pr / 8) / (8 * Real.exp 4 * 2 * (4 * extBound) + 1)) ^ 2
  have hReserveCap : 0 < reserveCap := by
    dsimp only [reserveCap]
    positivity
  let capBase := (capFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ ⟨floorRate, hFloor⟩).val
  have hCapBase : 0 < capBase :=
    (capFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ ⟨floorRate, hFloor⟩).property
  obtain ⟨capInv, M, hcapInv, hM₀, hInverse⟩ :=
    uvPrincipal_memberInverseReserves_uniform ε support pr hSupport hpr
  obtain ⟨capShell, κline, Ci, Cg, hcapShell, hκline, hCi, hCg, hShell⟩ :=
    uvPrincipal_shellControl_uniform support hSupport
  obtain ⟨capSmall, hcapSmall, hSmall⟩ := uvPrincipal_lineSmallness_of_scale Ci hCi.le
  let capSelected := min (min (min capBase reserveCap) 1) (min capInv (min capShell capSmall))
  have hCapSelected : 0 < capSelected := lt_min
    (lt_min (lt_min hCapBase hReserveCap) one_pos)
    (lt_min hcapInv (lt_min hcapShell hcapSmall))
  let scaleBase := (scaleFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ ⟨floorRate, hFloor⟩).val
  have hScaleBase : 0 < scaleBase :=
    (scaleFor ⟨support, hSupport⟩ ⟨lo, hlo⟩ ⟨floorRate, hFloor⟩).property
  let scaleSelected := min (min scaleBase receiverCap) 1
  have hScaleSelected : 0 < scaleSelected := lt_min (lt_min hScaleBase hReceiverCap) one_pos
  have hdegree : degree ≤ ε.val⁻¹ := by
    dsimp only [ε, degree]
    rw [inv_inv]
    linarith
  obtain ⟨s, b, P, hs, hb, hMass, hExp, _, _, _⟩ :=
    hSelect ε capSelected scaleSelected hCapSelected hScaleSelected
  have hsBase : s.val ≤ capBase :=
    (((hs.trans (min_le_left ..)).trans (min_le_left ..)).trans (min_le_left ..))
  have hsReserve : s.val ≤ reserveCap :=
    (((hs.trans (min_le_left ..)).trans (min_le_left ..)).trans (min_le_right ..))
  have hsOne : s.val ≤ 1 :=
    ((hs.trans (min_le_left ..)).trans (min_le_right ..))
  have hsInv : s.val ≤ capInv := (hs.trans (min_le_right ..)).trans (min_le_left ..)
  have hsShell : s.val ≤ capShell :=
    ((hs.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
  have hsSmall : s.val ≤ capSmall :=
    ((hs.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
  have hbBase : b ≤ scaleBase :=
    (hb.trans (min_le_left ..)).trans (min_le_left ..)
  have hbReceiver : b ≤ receiverCap :=
    (hb.trans (min_le_left ..)).trans (min_le_right ..)
  have hbOne : b ≤ 1 := hb.trans (min_le_right ..)
  let reserveDen := 8 * Real.exp 4 * 2 * (4 * extBound) + 1
  let reserveQuotient := (pr / 8) / reserveDen
  have hsReserveQuotient : s.val / 2 ≤ reserveQuotient ^ 2 := by
    have hs' : s.val ≤ 2 * reserveQuotient ^ 2 := by
      dsimp only [reserveCap, reserveQuotient, reserveDen] at hsReserve ⊢
      exact hsReserve
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [hs']
  have hmargin : pr / 4 - pr / 16 - 2 * (pr / 32) = pr / 8 := by ring
  have hscale : s.val / 2 ≤
      ((pr / 4 - pr / 16 - 2 * (pr / 32)) / reserveDen) ^ 2 := by
    rw [hmargin]
    simpa only [reserveQuotient, reserveDen] using hsReserveQuotient
  have hGeneralReserve := uvGeneralDegree_reserve_of_scale_le
    (η := pr / 16) (v := pr / 32) (rate := pr / 4) (ρ := 2) (G := 4 * extBound)
    (s := s.val / 2) (by norm_num) (mul_nonneg (by norm_num) hExtBound.le)
    (div_nonneg s.property.le (by norm_num))
    (by nlinarith [hpr]) hscale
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
        (min κline floorRate) s.val Ci Cg) := by
    intro i z
    obtain ⟨C⟩ := hShell i.val (P.fast i) (by rfl) (P.support_eq i).le
      hsShell z (P.O i z) (P.chart i z)
    have hs0 : (sourceFastSetup (P.fast i) z).s0.val = s.val := rfl
    simpa only [hs0] using
      (⟨C.shrinkSpatialExponent (lt_min hκline hFloor).le (min_le_left ..)⟩ :
        Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing (P.O i z) (vacuumPlanarSectionDiagonal (P.O i z) 0))
          (min κline floorRate) (sourceFastSetup (P.fast i) z).s0.val Ci Cg))
  have hFastSpatial : ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
      Summable (fun x : ℤ × ℤ =>
        firstIntegrationSpatialWeight
          (((min κline floorRate) / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2)) x *
          ‖dressedSourceFastSpatialMatrixElement (P.fast i) z x‖) := by
    intro i z
    have hExp : floorRate * Real.sqrt s.val ≤ P.C.rowExponent := (hExp i).2
    have hScale := Real.sqrt_le_sqrt (half_le_self s.property.le)
    have hden : 1 ≤ Real.sqrt (Real.sqrt 2) := by norm_num [Real.sqrt_le_iff]
    have hκ : min κline floorRate / Real.sqrt (Real.sqrt 2) ≤ floorRate := by
      apply (div_le_iff₀ (by positivity)).2
      calc min κline floorRate ≤ floorRate := min_le_right ..
        _ ≤ floorRate * Real.sqrt (Real.sqrt 2) := by
          nlinarith [mul_nonneg hFloor.le (Real.sqrt_nonneg (Real.sqrt 2))]
    have hWeight : ((min κline floorRate / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2)) ≤
        floorRate * Real.sqrt s.val := by
      calc
        _ ≤ floorRate * Real.sqrt (s.val / 2) :=
          mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _)
        _ ≤ floorRate * Real.sqrt s.val := mul_le_mul_of_nonneg_left hScale hFloor.le
    have hRowExponent :
        ((min κline floorRate) / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2) ≤
          P.C.rowExponent := hWeight.trans hExp
    exact uvPrincipalFastKernel_hb (κ' := min κline floorRate) (s₀' := s.val)
      (P.K i) z (P.fast i) z (P.covariance_eq i z)
      (lt_min hκline hFloor).le s.property.le hRowExponent
  have hparOut : ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
      ‖(sourceFastSetup (P.fast i) z).y‖ ≤ s.val := by
    intro i z
    have hy : (sourceFastSetup (P.fast i) z).y = z.val := by rfl
    rw [hy]
    calc
      ‖z.val‖ ≤ physicalChartParameterNorm z.val := vacuumPlanar_memberParameter_norm_le _
      _ ≤ b * s.val := z.property
      _ ≤ s.val := by nlinarith [P.hb.le, hbOne, s.property]
  have hsmallOut : ∀ (i : W.weights) (z : DressedSourceParameter s.val b),
      4 * (Ci * 4 ^ jetMaxOrder) * s.val ≤ 1 / 2 := by
    intro i z
    exact hSmall s.val s.property.le hsSmall
  refine ⟨⟨support, hSupport⟩, ⟨floorRate, hFloor⟩, ⟨extBound, hExtBound⟩,
    ⟨pr, hpr⟩, ⟨lo, hlo⟩, ⟨c₁, hc₁⟩, ⟨cΓ, hcΓ⟩, ?_⟩
  refine ⟨s, b, P, hsBase, hbBase, ?_, ?_⟩
  · simpa only [receiverCap] using hbReceiver
  refine ⟨ε, hdegree, hMass, hsOne, hbOne, hReserve, hA, ?_⟩
  refine ⟨M, κline, Ci, Cg, hM₀, hκline, hCi, hCg,
    hInverseOut, ?_⟩
  intro i z
  exact ⟨hShellOut i z, hFastSpatial i z, hparOut i z, hsmallOut i z⟩

end TiltedIsing.Impl.RG.Packet3
