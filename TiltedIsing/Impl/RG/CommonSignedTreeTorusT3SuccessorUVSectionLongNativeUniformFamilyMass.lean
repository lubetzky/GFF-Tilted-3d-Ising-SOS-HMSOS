-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeRootMassAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalActivityScale
import Mathlib.Tactic

/-! # Uniform all-orders carrier mass after the S-8 selection -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "𝓕" => SProd.sprod (Filter.atTop : Filter ℕ)
  (Filter.atTop : Filter (Finset HexVertex))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Uniform selector-side hypotheses for the eventual all-orders carrier estimate.  The
site, seed and stencil bounds are quantified after the selected pressure and source scale;
the remaining same-member analytic contracts are uniform over every eligible receiver tuple. -/
structure UVSectionLongNativeFamilyMassInputs
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo) : Type where
  Msite : ℝ
  Bsite : ℝ
  κline : ℝ
  Ci : ℝ
  Cg : ℝ
  Mline : ℝ
  c₁ : ℝ
  extBound : ℝ
  legBound : ℝ
  hMsite : 0 ≤ Msite
  hBsite : 0 < Bsite
  hκline : 0 < κline
  hCi : 0 < Ci
  hCg : 0 < Cg
  hMline : 0 ≤ Mline
  hc₁ : 0 < c₁
  hExt : 0 < extBound
  hLegBound : 0 ≤ legBound
  hReceiverCap : S.b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁)
  hReceiverLine : UVSectionLongNativeReceiverLineCoefficientCap Ci c₁
  hRate : 8 * Real.sqrt 3 * S.H.val * S.κ.val ≤ S.floorRate.val
  hFastRate : Real.rpow 2 (1 / 4 : ℝ) *
      (8 * Real.sqrt 3 * S.H.val * S.κ.val) ≤ κline
  hReserve : UVSectionLongNativeChartReserve (s := S.s) S.ρ
      (pressure.val / 16) (pressure.val / 32) (pressure.val / 4) extBound
  hColumn : ∀ (i : W.weights) (_z : DressedSourceParameter S.s.val S.b)
      (T : RGTorusShape) (twist : Fin 3 → ℂ),
      uvExternalL1 T (S.P.cut i) twist *
        uvReceivingColumnConst c₁ S.s.val (6 * S.b * S.s.val)
          (12 * S.b * S.s.val) ≤ 4 * extBound
  memberCaps : ∀ᶠ β : ℝ in Filter.atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange),
    ∃ Nsite : ℕ, ∀ (Nseed : ℕ), max N Nsite ≤ Nseed →
      UVSectionLongNativeSeedFloor Nsite Nseed ∧
      ∀ x : S8ReceiverTuple S Nseed β,
        UVSectionLongNativeSiteBudget (s8DatumOfTuple S x)
          (pressure.val / 16) Msite (pressure.val / 4) Bsite ∧
        UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo
          (pressure.val / 16) S.H.property hlo (by positivity [pressure.property]) ∧
        UVSectionLongNativeFastSampleMassCap (s8DatumOfTuple S x) Msite ∧
        UVSectionLongNativeFastLineData (s8DatumOfTuple S x) κline Ci Cg Mline ∧
        UVSectionLongNativeExternalRate (s8DatumOfTuple S x) ∧
        UVSectionLongNativeWeightedLegRateCap (s8DatumOfTuple S x)
          (8 * Real.sqrt 3 * S.H.val * S.κ.val) ∧
        UVSectionLongNativeFastLineNormCap (s8DatumOfTuple S x) κline Mline ∧
        (∑' z : QuotientHexVertex
            (rgPeriodLattice (s8DatumOfTuple S x).T.basis),
          uvWeightedLeg (s8DatumOfTuple S x).G (s8DatumOfTuple S x).frame
            (S.P.O (s8DatumOfTuple S x).i (s8DatumOfTuple S x).y)
            (s8DatumOfTuple S x).nativeIx (S.P.cut (s8DatumOfTuple S x).i)
            ((s8DatumOfTuple S x).receiverRadius
              (s8DatumOfTuple S x).hReceiverPoint)
            (8 * Real.sqrt 3 * S.H.val * S.κ.val) (S.s.val / 2) 1
            (fun z => uvSectionOwnerDist (s8DatumOfTuple S x).T 0 z.1) z) ≤
          ENNReal.ofReal legBound

/-- The normalized per-datum output in which all selected-member constants are visible. -/
@[expose] def UVSectionLongNativeRawMassBound
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x})
    (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    {β : ℝ} {Nseed : ℕ}
    (d : UVSectionS8JointMemberDatum F S.P β Nseed S.H.val S.floorRate.val
      S.Cd.val S.cd.val S.Y S.κ.val S.κ.val S.decay.val S.ρ S.radius.val S.amp.val S.cm.val)
    (t : ℕ × Finset HexVertex) : Prop :=
  let a := 8 * Real.sqrt 3 * S.H.val * S.κ.val
  let sc := S.s.val / 2
  let η := pressure.val / 16
  let v := pressure.val / 32
  let mark := ENNReal.ofReal (Real.exp (a ^ 2 * sc / (2 * η))) *
    ENNReal.ofReal (C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β)
  let Lfast := C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / sc)
  uvSectionS8AllOrdersRawChartMassAt d.toPhysicalDatum t S.κ.val S.ρ sc ≤
    ENNReal.ofReal (sc⁻¹ ^ 2 * (4 * C.extBound)⁻¹ *
      Real.exp (-(a / 2) * Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) *
      ((mark / (1 - 4 * ((ENNReal.ofReal (32 * Real.exp 4 * Lfast) * mark) /
        ENNReal.ofReal v))) * ENNReal.ofReal C.legBound)

/-- Pointwise raw-mass assembly with a uniform weighted-leg envelope. The constants
from the selected pressure, chart, and member appear explicitly and are therefore
available for the later moving-scale normalization. -/
theorem uvSectionS8AllOrdersRawChartMassAt_le_of_familyInputs
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (pressure : {x : ℝ // 0 < x}) (N : ℕ)
    (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S pressure N lo hlo)
    {β : ℝ} {Nseed Nsite : ℕ}
    (x : S8ReceiverTuple S Nseed β) (hseed : max N Nsite ≤ Nseed)
    (hFloor : UVSectionLongNativeSeedFloor Nsite Nseed)
    (hSite : UVSectionLongNativeSiteBudget (s8DatumOfTuple S x)
      (pressure.val / 16) C.Msite (pressure.val / 4) C.Bsite)
    (hStencil : UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo
      (pressure.val / 16) S.H.property hlo (by positivity [pressure.property]))
    (hFastSample : UVSectionLongNativeFastSampleMassCap (s8DatumOfTuple S x) C.Msite)
    (hFastData : UVSectionLongNativeFastLineData (s8DatumOfTuple S x)
      C.κline C.Ci C.Cg C.Mline)
    (hExternal : UVSectionLongNativeExternalRate (s8DatumOfTuple S x))
    (hWeightedRate : UVSectionLongNativeWeightedLegRateCap (s8DatumOfTuple S x)
      (8 * Real.sqrt 3 * S.H.val * S.κ.val))
    (hFastLineNorm : UVSectionLongNativeFastLineNormCap (s8DatumOfTuple S x)
      C.κline C.Mline)
    (hLeg : ∑' z : QuotientHexVertex
        (rgPeriodLattice (s8DatumOfTuple S x).T.basis),
      uvWeightedLeg (s8DatumOfTuple S x).G (s8DatumOfTuple S x).frame
        (S.P.O (s8DatumOfTuple S x).i (s8DatumOfTuple S x).y)
        (s8DatumOfTuple S x).nativeIx (S.P.cut (s8DatumOfTuple S x).i)
        ((s8DatumOfTuple S x).receiverRadius (s8DatumOfTuple S x).hReceiverPoint)
        (8 * Real.sqrt 3 * S.H.val * S.κ.val) (S.s.val / 2) 1
        (fun z => uvSectionOwnerDist (s8DatumOfTuple S x).T 0 z.1) z ≤
      ENNReal.ofReal C.legBound)
    (t : ℕ × Finset HexVertex) :
    UVSectionLongNativeRawMassBound S pressure N lo hlo C
      (s8DatumOfTuple S x) t := by
  classical
  let d := s8DatumOfTuple S x
  let η := pressure.val / 16
  let siteRate := pressure.val / 4
  let rate := pressure.val / 4
  let v := pressure.val / 32
  let a := 8 * Real.sqrt 3 * S.H.val * S.κ.val
  let κchart := S.κ.val
  let ρ := S.ρ
  have hH : 0 < S.H.val := S.H.property
  have hη : 0 < η := by dsimp only [η]; positivity [pressure.property]
  have hv : 0 < v := by dsimp only [v]; positivity [pressure.property]
  have haNonneg : 0 ≤ a := by
    dsimp only [a]
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hH))
      (le_of_lt S.κ.property)
  have hFloorRate : a ≤ S.floorRate.val := by
    dsimp only [a]
    exact C.hRate
  have hFastRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ C.κline := by
    dsimp only [a]
    exact C.hFastRate
  have hAbsorb : UVSectionLongNativeChartAbsorption κchart S.H.val a := by
    change S.κ.val * Real.sqrt (48 * S.H.val ^ 2) ≤ a / 2
    have hroot : Real.sqrt (48 * S.H.val ^ 2) = 4 * Real.sqrt 3 * S.H.val := by
      rw [show (48 : ℝ) * S.H.val ^ 2 = 3 * (4 * S.H.val) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      ring
    rw [hroot]
    dsimp only [a]
    ring_nf
    rfl
  have hAbsorb' : κchart * Real.sqrt (48 * S.H.val ^ 2) ≤ a / 2 := hAbsorb
  have hRadius :
      (d.T.scale : ℝ) / (24 * S.H.val) ≤ vacuumTreeSystole d.T / 4 :=
    vacuumTreeSystole_quarter_ge (F.D.slice β) d.hT
      ((F.D.shapeConstant_bound β d.hβ).trans S.shape)
  obtain ⟨chart, Mspec, A₀, _LfastFromMarkov, _Bw, hMarkov⟩ :=
    uvSectionLongNativeSelectedMarkovInputs_withSmallness_of_contracts d η C.Msite
      siteRate C.Bsite Nsite lo hH hlo hη hSite hFloor S.longNativeChartCaps hStencil
      haNonneg hFloorRate hFastRate hFastData hExternal hWeightedRate
  rcases hMarkov with ⟨hMspec, hA₀, hA₀η, hSpec, hStencil', hDet, hSite', hFast, _hBw⟩
  have hFastDataOrig := hFastData
  have hLeg' : (∑' z : QuotientHexVertex (rgPeriodLattice d.T.basis),
      uvWeightedLeg d.G d.frame (S.P.O d.i d.y) d.nativeIx (S.P.cut d.i)
        (d.receiverRadius d.hReceiverPoint) a (S.s.val / 2) 1
        (fun z => uvSectionOwnerDist d.T 0 z.1) z) ≤ ENNReal.ofReal C.legBound := by
    simpa only [d, a] using hLeg
  obtain ⟨κShell, ρShell, δShell, CiShell, CgShell, CpShell, Ci'Shell, Cg'Shell,
    Cp'Shell, hCaps, hShell, hInverse⟩ := uvSectionS8JointMemberPlanarReserves d
  rcases hShell with ⟨hCorrection, hNative, _, _⟩
  rcases hCorrection with ⟨hC⟩
  rcases hFastData with ⟨_, hDiagonalBase, _, _, _⟩
  have hDiagonal : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing (S.P.O d.i d.y) (vacuumPlanarSectionDiagonal (S.P.O d.i d.y) 0))
      C.κline S.s.val C.c₁ C.Cg) :=
    hDiagonalBase.map (fun Hdiag => Hdiag.monoConst C.hReceiverLine le_rfl)
  rcases hDiagonal with ⟨hDiagonal⟩
  have ⟨hsep, hslow⟩ := uvSectionLongNativeGeometry_of_jointMember d
  have ⟨hq, hColumnHere⟩ := uvSectionLongNativeEntryColumnAndCompensator_of_receiverCap
    d C.c₁ C.extBound C.hc₁ C.hReceiverCap C.hColumn
  let setup := sourceFastSetup d.frame.family d.frame.member
  have hsetupScale : setup.s0.val = S.s.val := by
    change (sourceFastSetup d.frame.family d.frame.member).s0.val = S.s.val
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    rfl
  have hsetupSmall : setup.s0.val ≤ 1 := by
    rw [hsetupScale]
    exact hCaps.scale
  have hsetupY : ‖setup.y‖ ≤ S.b * setup.s0.val := by
    change ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤
      S.b * (sourceFastSetup d.frame.family d.frame.member).s0.val
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    rw [show (sourceFastSetup (S.P.fast d.i) d.y).y = d.y.val by rfl,
      show (sourceFastSetup (S.P.fast d.i) d.y).s0.val = S.s.val by rfl]
    exact (vacuumPlanar_memberParameter_norm_le d.y.val).trans d.y.property
  have ⟨hk0, hk1⟩ := uvSectionLongNativeCompensatorCaps_of_jointMember d hsetupSmall hsetupY
  let cut := S.P.cut d.i
  let w := (S.P.K d.i).weights
  have hw : cut.cutoff.weights = w := by
    dsimp only [cut, w]
    rw [S.P.cut_eq d.i]
    simpa only [firstParametersCutoff] using (S.P.weight_eq d.i).symm
  let Rlong := vacuumTreeSystole d.T / 4
  have hRlong : (d.T.scale : ℝ) / (24 * S.H.val) ≤ Rlong := hRadius
  have hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) (S.P.O d.i d.y)
      (CpShell + Cp'Shell + S.floorRate.val / 320) := by
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    exact hInverse
  have hC' := hC
  have hAbar : 0 < 4 * C.extBound := by positivity [C.hExt]
  have hA : uvExternalL1 d.T cut d.G.twist *
      uvReceivingColumnConst C.c₁ S.s.val (6 * S.b * S.s.val)
        (12 * S.b * S.s.val) ≤ 4 * C.extBound := by
    simpa only [cut] using hColumnHere
  have hReserve' : η + 2 * ((ρ * Real.sqrt (S.s.val / 2) * (4 * C.extBound)) *
      (4 * Real.exp 4)) + 2 * v ≤ rate := by
    have hrsv := C.hReserve
    change η + 2 * ((ρ * Real.sqrt (S.s.val / 2) * (4 * C.extBound)) *
      (4 * Real.exp 4)) + 2 * v ≤ rate at hrsv
    exact hrsv
  have hUnit := d.hGridUnit
  let lenF : ∀ k n, Fin (n + 2) → UVNativeFieldHistory d.T k → Option ℝ :=
    fun k n i h => uvSectionConsumerCarrierLength (F.D.slice β) d.hT 0 i h
  obtain ⟨hdom, hlen⟩ := uvSectionLongNativeConsumerLengthContracts d Rlong
  let V := uvSectionEndpoints (F.D.slice β) d.T 0 (uvSectionS8WindowPatch t)
  let Lfast := C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2))
  have hFastCap := uvSectionLongNativeFastLine_of_selectedData d C.hFastRate hFastDataOrig
  have hFastCap' :
      (let f (q : HexCoord ⧸ torusFirstStepModePeriodLattice d.T) :=
        (Fintype.card X[d.T] : ℂ)⁻¹ *
          ∑ χ : AddChar (HexCoord ⧸ Γ[d.T]) ℂ,
            uvTaggedNativeFastSample d.G d.frame (S.P.O d.i d.y) 1 χ * χ (-q)
       firstStepTorusWeightedNorm Γ[d.T]
          ((8 * Real.sqrt 3 * S.H.val * S.κ.val) * Real.sqrt (S.s.val / 2)) f ≤ Lfast) := by
    dsimp only [Lfast]
    have hlineCap :
        firstStepPlanarWeightedNorm
          ((C.κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (S.s.val / 2))
          (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) +
          8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)) ≤
        C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)) := by
      calc
        _ = 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)) +
            firstStepPlanarWeightedNorm
              ((C.κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (S.s.val / 2))
              (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) := by ring
        _ ≤ 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)) + C.Mline :=
          add_le_add_right hFastLineNorm _
        _ = _ := by ring
    simpa only [d] using hFastCap.trans hlineCap
  have hgeneric' := PhysicalT3Successor.uvSlottedLong_chartMass_allOrders_tsum_le_of_rootProfile
    (F.D.slice β) (β := β) (hβ := d.hβ) (ξ := d.ξ.val) (hξ := d.hξ) d.Q
    d.hT d.G d.frame (S.P.O d.i d.y)
    hR hC' hDiagonal hCaps.scale hk0 hk1 hq d.nativeIx cut
      (r := d.receiverRadius d.hReceiverPoint) d.hReceiverNonzero
    V lenF Rlong 1 (uvSectionEmitterDistance d.T 0)
      (fun z => momentumNorm_nonneg _)
    (by norm_num) hdom hlen (κc := κchart) (sc := S.s.val / 2) (Hs := S.H.val)
      (ρ := ρ) (by linarith [S.rho]) (le_of_lt S.κ.property)
      (half_pos S.s.property) (by linarith [hCaps.scale]) hH d.hTShape hAbar hA w hw
    hsep hslow chart hUnit.1 hUnit.2.1 hUnit.2.2
    (η := η) (A₀ := A₀) (M := C.Msite) (sMax := S.s.val / 2) (a := a) (v := v)
    (rate := rate) (Lfast := Lfast) hη hA₀ hA₀η hFastSample.1 (by rfl) haNonneg hv hReserve'
    (ENNReal.ofReal (C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β))
    (ENNReal.ofReal C.legBound) hLeg' hAbsorb' hRlong
    hFastSample.2 hStencil' hDet hFastCap' hSite'
  have hRaw : uvSectionS8AllOrdersRawChartMassAt d.toPhysicalDatum t κchart ρ
      (S.s.val / 2) ≤
      ENNReal.ofReal ((S.s.val / 2)⁻¹ ^ 2 * (4 * C.extBound)⁻¹ *
        Real.exp (-(a / 2) * Real.sqrt ((S.s.val / 2) * Rlong))) *
        (((ENNReal.ofReal (Real.exp (a ^ 2 * (S.s.val / 2) / (2 * η))) *
            ENNReal.ofReal (C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β)) /
          (1 - 4 * ((ENNReal.ofReal (32 * Real.exp 4 * Lfast) *
            (ENNReal.ofReal (Real.exp (a ^ 2 * (S.s.val / 2) / (2 * η))) *
              ENNReal.ofReal (C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β))) /
            ENNReal.ofReal v))) * ENNReal.ofReal C.legBound) := by
    convert hgeneric' using 1 <;>
      simp only [uvSectionS8AllOrdersRawChartMassAt, uvSectionS8AllOrdersRawCoefficientAt,
        lenF, cut, Rlong, V, UVSectionS8JointMemberDatum.toPhysicalDatum,
        Function.comp_apply, neg_mul] <;> rfl
  simpa only [UVSectionLongNativeRawMassBound, d, a, η, v, κchart, ρ, Rlong,
    Lfast] using hRaw

-- Family-level filter and budget extraction follows below.

end TiltedIsing.Impl.RG.Packet3
