-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalPinCore
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalAfterFloor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionHCoreSiteBudgetCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionCallback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionMixedScaleProfile
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionProfileAtReserves
import Mathlib.Tactic

/-! # Mixed scale exceptional row and profile bridges for S-8 -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "Pos" => {x : ℝ // 0 < x}

/-- The selected native row estimate accepts the actual receiving column cost. This keeps
the row scale independent from the degree weight used by the all-input tuple pin. -/
theorem consultRow_of_mass
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b β : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β)
    (Arow c₁ scale κ₀ κ₁ R κ' s' Cint Cgram κ cΓ : ℝ)
    (hArow : 0 < Arow)
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup d.frame.family d.frame.member)
      (P.O d.i d.y) R)
    (hC : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ' s' Cint Cgram)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y)
        (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0)) κ scale c₁ cΓ)
    (hscale : scale ≤ 1) (hκ₀ : ∀ w,
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup d.frame.family d.frame.member)
        w none‖ ≤ κ₀)
    (hκ₁ : ∀ w,
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup d.frame.family d.frame.member)
        w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup d.frame.family d.frame.member)
        w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / scale)) * (κ₀ + scale * κ₁) < 1)
    (hradius : d.receivingRadius ≠ 0)
    (hColumn : uvExternalL1 d.T (P.cut d.i) d.G.twist *
      uvReceivingColumnConst c₁ scale κ₀ κ₁ ≤ Arow) :
    S8ExceptionalRowPinCap d Arow := by
  intro k n i h e
  have hdegree : physicalT3OuterEmittedDegree h.val = n + 2 := e.symm
  have hMass := uvSectionNativeHistoryAbsolutePinnedMass_le_of_nativePinnedRow
    F β d.ξ d.hT d.G d.frame (P.O d.i d.y) hR hC H hscale hκ₀ hκ₁ hq
    d.nativeIx (P.cut d.i) hradius i h hdegree
  have hColumnNonneg : 0 ≤ uvExternalL1 d.T (P.cut d.i) d.G.twist *
      uvReceivingColumnConst c₁ scale κ₀ κ₁ :=
    mul_nonneg (uvExternalL1_nonneg d.T (P.cut d.i) d.G.twist)
      (uvReceivingColumnConst_nonneg H.line_pos H.scale_pos
        (le_trans (norm_nonneg _) (hκ₀ 0))
        (le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hκ₁ 0)) hq)
  have hpow :
      (uvExternalL1 d.T (P.cut d.i) d.G.twist *
        uvReceivingColumnConst c₁ scale κ₀ κ₁)^(n+1) ≤ Arow^(n+1) :=
    pow_le_pow_left₀ hColumnNonneg hColumn _
  let q := uvFieldHistoryTupleEquiv d.T k h
  have hdegq : q.2.degree = n + 2 := by
    rw [uvFieldHistoryTupleEquiv_degree, hdegree]
  have hassign : q.2.assign (n := 1) (fun _ => 0) = h.val := by
    have hfield : uvFieldHistoryOfTree q.2 = h :=
      (uvFieldHistoryTupleEquiv d.T k).left_inv h
    have htmp := congrArg Subtype.val hfield
    change q.2.assign (n := 1) (fun _ => 0) = h.val at htmp
    exact htmp
  have hleg₀ := uvPinnedLegNorm_emitter d.G d.frame (P.O d.i d.y) d.nativeIx
    (P.cut d.i) d.receivingRadius q.2 (Fin.cast hdegq.symm i) (fun _ => 0)
  let qdegree : {a : PhysicalTorusOuterHistory
      (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge)
        (∅ : Finset CoefficientRgEdge)) (k+1) 1 //
      physicalT3OuterEmittedDegree a = n+2} :=
    ⟨q.2.assign (n := 1) (fun _ => 0), hdegq⟩
  let hdegree' : {a : PhysicalTorusOuterHistory
      (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge)
        (∅ : Finset CoefficientRgEdge)) (k+1) 1 //
      physicalT3OuterEmittedDegree a = n+2} := ⟨h.val, hdegree⟩
  have hdegreeEq : qdegree = hdegree' := by
    apply Subtype.ext
    exact hassign
  have hlabel := congrArg
    (fun z : {a : PhysicalTorusOuterHistory
      (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge)
        (∅ : Finset CoefficientRgEdge)) (k+1) 1 //
      physicalT3OuterEmittedDegree a = n+2} =>
      physicalT3OuterEmittingLabel z.val (Fin.cast z.property.symm i)) hdegreeEq
  have hleg : uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx
      (P.cut d.i) d.receivingRadius (q.2.emitter (Fin.cast hdegq.symm i)).2 =
      uvPinnedLeg d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius
        (physicalT3OuterEmittingLabel h.val (Fin.cast hdegree.symm i)) /
      uvSlotKappa d.T (physicalT3OuterEmittingLabel h.val
        (Fin.cast hdegree.symm i)).2 := by
    calc
      _ = uvPinnedLeg d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
          d.receivingRadius
          (physicalT3OuterEmittingLabel
            (q.2.assign (n := 1) (fun _ => 0)) (Fin.cast hdegq.symm i)) /
          uvSlotKappa d.T (physicalT3OuterEmittingLabel
            (q.2.assign (n := 1) (fun _ => 0)) (Fin.cast hdegq.symm i)).2 := hleg₀
      _ = _ := congrArg
        (fun z => uvPinnedLeg d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
          d.receivingRadius z / uvSlotKappa d.T z.2) hlabel
  have hlegNonneg : 0 ≤ uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx
      (P.cut d.i) d.receivingRadius (q.2.emitter (Fin.cast hdegq.symm i)).2 := by
    rw [hleg]
    exact div_nonneg (uvPinnedLeg_nonneg d.G d.frame (P.O d.i d.y) d.nativeIx
      (P.cut d.i) d.receivingRadius
      (physicalT3OuterEmittingLabel h.val (Fin.cast hdegree.symm i)))
      (uvSlotKappa_pos d.T _).le
  have hLegProduct :
      (uvPinnedLeg d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius
        (physicalT3OuterEmittingLabel h.val (Fin.cast hdegree.symm i)) /
        uvSlotKappa d.T (physicalT3OuterEmittingLabel h.val
          (Fin.cast hdegree.symm i)).2) *
        (uvExternalL1 d.T (P.cut d.i) d.G.twist *
          uvReceivingColumnConst c₁ scale κ₀ κ₁)^(n+1) ≤
      uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx
        (P.cut d.i) d.receivingRadius (q.2.emitter (Fin.cast hdegq.symm i)).2 *
        Arow^(n+1) := by
    calc
      _ = uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx
            (P.cut d.i) d.receivingRadius
            (q.2.emitter (Fin.cast hdegq.symm i)).2 *
          (uvExternalL1 d.T (P.cut d.i) d.G.twist *
            uvReceivingColumnConst c₁ scale κ₀ κ₁)^(n+1) := by rw [← hleg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hlegNonneg
  let bbf : PhysicalTorusOuterHistory
      (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge)
        (∅ : Finset CoefficientRgEdge)) (k+1) 1 → ℂ := fun a =>
    physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist
      (physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y)
        (P.cut d.i) d.receivingRadius d.G.sites 0)
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) a Fin.elim0
  have hFactor : ‖bbf (q.2.assign (n := 1) (fun _ => 0))‖ = ‖bbf h.val‖ :=
    congrArg (fun z => ‖bbf z‖) hassign
  have hReal : ‖bbf h.val‖ *
      ((uvPinnedLeg d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
        d.receivingRadius (physicalT3OuterEmittingLabel h.val (Fin.cast hdegree.symm i)) /
        uvSlotKappa d.T (physicalT3OuterEmittingLabel h.val
          (Fin.cast hdegree.symm i)).2) *
        (uvExternalL1 d.T (P.cut d.i) d.G.twist *
          uvReceivingColumnConst c₁ scale κ₀ κ₁)^(n+1)) ≤
      ‖bbf (q.2.assign (n := 1) (fun _ => 0))‖ *
        (uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx
          (P.cut d.i) d.receivingRadius (q.2.emitter (Fin.cast hdegq.symm i)).2 *
        Arow^(n+1)) := by
    exact mul_le_mul_of_nonneg_left hLegProduct (norm_nonneg _)
  have hENN := ENNReal.ofReal_le_ofReal hReal
  calc
    _ ≤ ENNReal.ofReal (‖bbf h.val‖ *
        (uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx
          (P.cut d.i) d.receivingRadius
          (q.2.emitter (Fin.cast hdegq.symm i)).2 * Arow^(n+1))) :=
      hMass.trans hENN
    _ = ENNReal.ofReal (‖bbf (q.2.assign (n := 1) (fun _ => 0))‖ *
        (uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx
          (P.cut d.i) d.receivingRadius
          (q.2.emitter (Fin.cast hdegq.symm i)).2 * Arow^(n+1))) := by
      exact congrArg ENNReal.ofReal
        (congrArg (fun z : ℝ => z *
          (uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx
            (P.cut d.i) d.receivingRadius
            (q.2.emitter (Fin.cast hdegq.symm i)).2 * Arow^(n+1))) hFactor.symm)

/-- Convert the mixed-scale physical row and tuple pins into the selected all-orders profile.
The tuple pin carries degree weight `t`; the row pin carries the actual column scale `Arow`. -/
theorem consultProfile_of_mass
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) {β : ℝ} {Nseed : ℕ}
    (x : S8ReceiverTuple S Nseed β)
    {η Arow t K δ : ℝ} (B : ℕ → ℝ)
    (hArow : 0 < Arow) (ht : 0 < t)
    (hRow : S8ExceptionalRowPinCap (s8DatumOfTuple S x).toPhysicalDatum Arow)
    (hTuplePin : S8ExceptionalTuplePinCap (s8DatumOfTuple S x).toPhysicalDatum η t B)
    (hConst : ∀ n, B n * (Arow / t)^(n+1) = K * δ * (Arow / t)^(n+2)) :
    S8ExceptionalReceiverProfile S β Nseed η Arow t K δ x := by
  let d := (s8DatumOfTuple S x).toPhysicalDatum
  have hProfile := uvSectionNativeHistoryAbsoluteSizeProfile_le_of_twoScaleRowEstimate_and_allInputTuplePin
    (F := F.D.slice β) (β := β) (ξ := d.ξ) (hT := d.hT) (G := d.G)
    (S := d.frame) (O := S.P.O d.i d.y) (ix := d.nativeIx)
    (cut := S.P.cut d.i) (r := d.receivingRadius) (η := η)
    (Arow := Arow) (t := t) (B := B)
    hArow ht hRow hTuplePin
  have hProfile' := fun n i => by
    have h := hProfile n i
    exact h.trans_eq (congrArg ENNReal.ofReal (hConst n))
  exact hProfile'

/-- Build the all-input tuple pin at the carrier's degree scale from one selected chart and
its p/4 site budget. The owner-distance cap keeps the spatial decay at the original S.s scale. -/
theorem consultTuplePin_of_mass
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (p : {x : ℝ // 0 < x}) (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S p N lo hlo)
    {β : ℝ} {Nseed Nsite : ℕ} (x : S8ReceiverTuple S Nseed β)
    (tRoot : ℝ) (htRoot : 0 < tRoot)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed)
    (hSiteBudget : UVSectionLongNativeSiteBudget (s8DatumOfTuple S x)
      (p.val / 16) C.Msite
      (p.val / 16 + 2 * (tRoot * (4 * Real.exp 4)) + 2 * (p.val / 32)) C.Bsite)
    (hStencil : UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo
      (p.val / 16) S.H.property hlo (by positivity [p.property]))
    (hFastSample : UVSectionLongNativeFastSampleMassCap (s8DatumOfTuple S x) C.Msite)
    (hFastData : UVSectionLongNativeFastLineData (s8DatumOfTuple S x)
      C.κline C.Ci C.Cg C.Mline)
    (hFastLineNorm : UVSectionLongNativeFastLineNormCap (s8DatumOfTuple S x)
      C.κline C.Mline)
    (hCarrier : (∑' z : QuotientHexVertex
        (rgPeriodLattice (s8DatumOfTuple S x).T.basis),
      uvWeightedLeg (s8DatumOfTuple S x).G (s8DatumOfTuple S x).frame
        (S.P.O (s8DatumOfTuple S x).i (s8DatumOfTuple S x).y)
        (s8DatumOfTuple S x).nativeIx (S.P.cut (s8DatumOfTuple S x).i)
        ((s8DatumOfTuple S x).receiverRadius
          ((s8DatumOfTuple S x).hReceiverPoint))
        (8 * Real.sqrt 3 * S.H.val * S.κ.val) (S.s.val / 2) 1
        (fun z => uvSectionOwnerDist (s8DatumOfTuple S x).T 0 z.1) z) ≤
      ENNReal.ofReal C.legBound)
    (hDen : ENNReal.ofReal (1 / 2 : ℝ) ≤
      1 - 4 * (ENNReal.ofReal
        (32 * Real.exp 4 * (C.Mline +
          8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)))) *
        ENNReal.ofReal (C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β) /
        ENNReal.ofReal (p.val / 32))) :
    S8ExceptionalTuplePinCap (s8DatumOfTuple S x).toPhysicalDatum (p.val / 16) tRoot
      (fun _ => (2 * C.legBound / tRoot) *
        (C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β)) := by
  classical
  let jd := s8DatumOfTuple S x
  let d := jd.toPhysicalDatum
  let η : ℝ := p.val / 16
  let v : ℝ := p.val / 32
  let δ : ℝ := C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β
  let Gline : ℝ := 32 * Real.exp 4 *
    (C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)))
  let KPin : ℝ := 2 * C.legBound / tRoot
  let Bpin : ℕ → ℝ := fun _ => KPin * δ
  have hη : 0 < η := by dsimp [η]; exact div_pos p.property (by norm_num)
  have hv : 0 < v := by dsimp [v]; exact div_pos p.property (by norm_num)
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    exact mul_nonneg C.hBsite.le (s8ExceptionalMovingScale_nonneg S β)
  have hGline : 0 ≤ Gline := by
    dsimp [Gline]
    have hs : 0 < S.s.val / 2 := by positivity [S.s.property]
    positivity [C.hMline, C.hCi]
  have hKPin : 0 ≤ KPin := by
    dsimp [KPin]
    exact div_nonneg (mul_nonneg (by norm_num) C.hLegBound) htRoot.le
  have hPinBase : tRoot * KPin = 2 * C.legBound := by
    dsimp [KPin]
    field_simp [ne_of_gt htRoot]
  have hPinBudget : ∀ n, (ENNReal.ofReal δ /
      (1 - 4 * (ENNReal.ofReal Gline * ENNReal.ofReal δ / ENNReal.ofReal v))) *
      ENNReal.ofReal C.legBound ≤ ENNReal.ofReal (tRoot * Bpin n) := by
    have hBudget := s8ExceptionalPinBudget_of_selectedScaleAndDenominatorReserves
      (A := tRoot) (t := tRoot) (KExc := KPin) (Bw := C.legBound)
      (Gline := Gline) (v := v) (δ := δ) hδ htRoot htRoot hKPin le_rfl
      (by rw [div_self (ne_of_gt htRoot), one_pow, mul_one, ← hPinBase]) hDen
    intro n
    simpa only [Bpin, KPin, div_self (ne_of_gt htRoot), one_pow, mul_one,
      η, v, δ, Gline] using hBudget n
  rcases hSiteBudget with ⟨siteChart, hSiteDet, hSiteMass⟩
  let chart : ∀ q : TorusFirstTreesInput d.T
      (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge)
        (∅ : Finset CoefficientRgEdge)), Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern q) := siteChart
  have hWeights : (S.P.cut jd.i).cutoff.weights = (S.P.K jd.i).weights := by
    let cut := S.P.cut jd.i
    let w := (S.P.K jd.i).weights
    have hw : cut.cutoff.weights = w := by
      dsimp only [cut, w]
      rw [S.P.cut_eq jd.i]
      simpa only [firstParametersCutoff] using (S.P.weight_eq jd.i).symm
    exact hw
  have hRadius : d.receivingRadius ≠ 0 := by
    rw [UVSectionS8JointMemberDatum.toPhysicalDatum_receivingRadius]
    exact (x.signed x.h₀).1
  have hGeometry := uvSectionLongNativeGeometry_of_jointMember jd
  have hSeparation : 6 * (S.P.cut jd.i).cutoff.d.val <
      ‖liquidRootPlus (S.P.cut jd.i).cutoff.weights -
        liquidRootMinus (S.P.cut jd.i).cutoff.weights‖ := hGeometry.1
  have hSlow : ∀ i, physicalTorusUVIntegratedDiagonal d.G
      (S.P.O d.i d.y) 0 i ≠ 0 →
        0 < torusFirstStepActualModeCutoff (S.P.cut d.i).cutoff
          d.G.twist (d.G.grid i).2⁻¹ := by
    intro i hi
    exact hGeometry.2 i hi
  have hTwist := x.p.unit
  have hMass : (Fintype.card
      (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℝ)⁻¹ *
      (∑ χ : AddChar (HexCoord ⧸ Γ[d.T]) ℂ,
        ‖uvTaggedNativeFastSample d.G d.frame (S.P.O d.i d.y) 1 χ‖) ≤ C.Msite :=
    hFastSample.2
  obtain ⟨_Mspec, _hMspec, _hSpec, hError⟩ :=
    uvSectionLongNativeStencilInput_of_caps jd Nsite lo η S.H.property hlo hη
      hStencil hSeed
  have hCarrier' := s8ExceptionalCarrierCap_of_weightedLeg d
    (scale := S.s.val) (a := 8 * Real.sqrt 3 * S.H.val * S.κ.val)
    (Bw := C.legBound) (by
      simpa only [d, UVSectionS8JointMemberDatum.toPhysicalDatum,
        PhysicalT3Successor.uvWeightedLeg] using hCarrier)
  have hDet : ∀ q tag,
      vacuumTorusEndpointSplitMass d.Q d.hT (S.P.K jd.i).weights d.G.twist tag q ≠ 0 →
      ‖((chart q tag).patchMatrix (S.P.K jd.i).weights d.G.twist).det‖ ≠ 0 := by
    intro q tag hq
    exact hSiteDet q tag hq
  have hSiteMass' := fun z => by simpa only [one_mul] using hSiteMass z
  have hActivity : ∀ z, (∑' q : TorusFirstTreesInput d.T
      (Finset.image (rgPlanarEdgeOrbit d.T ∘ torusFirstStepSourceEdge)
        (∅ : Finset CoefficientRgEdge)),
      if z ∈ torusFirstTreesInputSupport q then
        (if q.isLeft then
          ENNReal.ofReal (Real.exp ((tRoot * (4 * Real.exp 4)) *
            (physicalTorusOuterWords (fun _ : Fin 1 => q) 0).length)) *
            (ENNReal.ofReal (Real.exp (η * vacuumTorusInputSize q)) *
              ENNReal.ofReal (uvUnaryTorusPatchActivity d.Q d.hT
                (S.P.K jd.i).weights d.G.twist η C.Msite chart q))
        else 0) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
          (torusFirstTreesInputSupport q)
      else 0) ≤ ENNReal.ofReal δ := by
    intro z
    simpa [Real.exp_zero, ENNReal.ofReal_one, η, v, δ] using
      (uvNativeTuple_rootedActivity_le_of_incidentCap
        (fun q => ENNReal.ofReal (uvUnaryTorusPatchActivity d.Q d.hT
          (S.P.K jd.i).weights d.G.twist η C.Msite chart q))
        (t := tRoot) (K := 4 * Real.exp 4) (η := η) (v := v)
        (rate := η + 2 * (tRoot * (4 * Real.exp 4)) + 2 * v) (C := 0)
        (by positivity) le_rfl (ENNReal.ofReal δ) hSiteMass' z)
  have hLine := s8ExceptionalDatumPinCore_line_of_fastLineCaps
    S p C x hFastData hFastLineNorm
  have hTuple : S8ExceptionalTuplePinCap d η tRoot Bpin := by
    intro n slot
    exact uvSectionNativeHistory_allInputTuplePin_physical_of_taggedBudget
      (hβ := d.hβ) (hξ := d.hξ) (Q := d.Q) (hT := d.hT) (G := d.G)
      (cut := S.P.cut d.i) (S := d.frame) (O := S.P.O d.i d.y)
      (ix := d.nativeIx) (w := (S.P.K jd.i).weights) (hw := hWeights)
      (r := d.receivingRadius) hRadius hSeparation (scale := tRoot) hSlow chart
      hTwist.1 hTwist.2.1 hTwist.2.2 hη
      (by
        have hA₀ := s8ExceptionalStencilNumerics η hη
        exact hA₀.1)
      (by
        have hA₀ := s8ExceptionalStencilNumerics η hη
        exact hA₀.2)
      C.hMsite htRoot hv (Gline := ENNReal.ofReal Gline)
      (δ := ENNReal.ofReal δ) (B := Bpin) (Bw := C.legBound)
      (a := 8 * Real.sqrt 3 * S.H.val * S.κ.val) (s' := S.s.val)
      (by positivity [S.H.property, S.κ.property]) hMass hError hDet hLine
      hActivity hCarrier' hPinBudget n slot
  exact hTuple

/-- The selected family mass record supplies the mixed-scale exceptional profile and reserve.
The row uses the actual selected column bound `3 * C.extBound`, while the tuple pin uses the
carrier degree weight `4 * ρ * sqrt(s/2) * C.extBound`. -/
theorem consultSelectedProfileAndReserve_afterFloor_of_mass
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (p : {x : ℝ // 0 < x}) (N : ℕ)
    (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S p N lo hlo)
    (hGuards : S8SelectedReceiverGuards S p)
    (hDiagonalAt : S8SelectedLongNativeCapsDiagonalAt S p.val C.extBound)
    {rate : ℝ} (hRate : 0 ≤ rate) :
    ∀ᶠ β : ℝ in atTop, ∀ _hβ : β ∈ (F.D.slice β).betaRange,
      ∃ k : ℕ, ∀ Nseed : ℕ, max N k ≤ Nseed →
        ∀ x : S8ReceiverTuple S Nseed β,
          S8ExceptionalReceiverProfile S β Nseed (p.val / 16)
            (3 * C.extBound)
            (4 * S.ρ * Real.sqrt (S.s.val / 2) * C.extBound)
            (2 * C.legBound * C.Bsite / (3 * C.extBound))
            (coefficientRgMovingScale S.Cd.val S.cd.val β) x ∧
          S8ExceptionalReceiverReserve S β Nseed (p.val / 16) rate x := by
  classical
  let η : ℝ := p.val / 16
  let v : ℝ := p.val / 32
  let Abar : ℝ := 3 * C.extBound
  let tRoot : ℝ := 4 * S.ρ * Real.sqrt (S.s.val / 2) * C.extBound
  let Ksize : ℝ := 2 * C.legBound * C.Bsite / Abar
  let Gline : ℝ := 32 * Real.exp 4 *
    (C.Mline + 8 * ((C.Ci * 4 ^ jetMaxOrder) / (S.s.val / 2)))
  have hη : 0 < η := by dsimp [η]; exact div_pos p.property (by norm_num)
  have hv : 0 < v := by dsimp [v]; exact div_pos p.property (by norm_num)
  have hAbar : 0 < Abar := by dsimp [Abar]; positivity [C.hExt]
  have htRoot : 0 < tRoot := by
    dsimp [tRoot]
    positivity [S.rho, S.s.property, C.hExt]
  have hKsize : 0 ≤ Ksize := by
    dsimp [Ksize]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) C.hLegBound) C.hBsite.le)
      hAbar.le
  have hScaleCap :
      S.ρ * Real.sqrt (S.s.val / 2) * (4 * C.extBound) ≤
        (1 / (64 * Real.exp 4)) * p.val := by
    have hReserve := C.hReserve
    dsimp [UVSectionLongNativeChartReserve] at hReserve
    have hReserve' : p.val / 8 + 8 * Real.exp 4 *
        (S.ρ * Real.sqrt (S.s.val / 2) * (4 * C.extBound)) ≤ p.val / 4 := by
      calc
        _ = p.val / 16 +
            2 * ((S.ρ * Real.sqrt (S.s.val / 2) * (4 * C.extBound)) *
              (4 * Real.exp 4)) + 2 * (p.val / 32) := by ring
        _ ≤ p.val / 4 := hReserve
    have hOverhead : 8 * Real.exp 4 *
        (S.ρ * Real.sqrt (S.s.val / 2) * (4 * C.extBound)) ≤ p.val / 8 := by
      linarith
    have hDiv : S.ρ * Real.sqrt (S.s.val / 2) * (4 * C.extBound) ≤
        p.val / (64 * Real.exp 4) := by
      apply (le_div_iff₀ (by positivity : 0 < 64 * Real.exp 4)).2
      calc
        (S.ρ * Real.sqrt (S.s.val / 2) * (4 * C.extBound)) *
            (64 * Real.exp 4) =
          8 * (8 * Real.exp 4 *
            (S.ρ * Real.sqrt (S.s.val / 2) * (4 * C.extBound))) := by ring
        _ ≤ 8 * (p.val / 8) := mul_le_mul_of_nonneg_left hOverhead (by norm_num)
        _ = p.val := by ring
    calc
      _ ≤ p.val / (64 * Real.exp 4) := hDiv
      _ = (1 / (64 * Real.exp 4)) * p.val := by ring
  have hCore := uvSectionHCoreDiagonalSiteBudget_of_familyInputs_and_reserveCap
    S p N lo hlo C (1 / (64 * Real.exp 4)) le_rfl hScaleCap
  have hGline : 0 ≤ Gline := by
    dsimp [Gline]
    have hs : 0 < S.s.val / 2 := by positivity [S.s.property]
    positivity [C.hMline, C.hCi]
  have hScaledGline : 0 ≤ C.Bsite * Gline :=
    mul_nonneg C.hBsite.le hGline
  have hDen := s8ExceptionalDenominatorReserve_eventually S hScaledGline hv
  have hDelta : ∀ β, 0 ≤ coefficientRgMovingScale S.Cd.val S.cd.val β :=
    s8ExceptionalMovingScale_nonneg S
  let Nexc : ℕ := ⌈(4 * rate^2 * (S.s.val / 2)) /
    (η^2 * F.D.cstar^2)⌉₊
  have hNexc : (4 * rate^2 * (S.s.val / 2)) /
      (η^2 * F.D.cstar^2) ≤ (Nexc : ℝ) := by
    dsimp only [Nexc]
    exact Nat.le_ceil _
  filter_upwards [C.memberCaps, hCore, hDen] with β hCapsβ hCoreβ hDenβ
  intro hβ
  rcases hCapsβ hβ with ⟨Nsite, hCaps⟩
  rcases hCoreβ hβ with ⟨kcore, hCoreAt⟩
  let k := max kcore Nexc
  refine ⟨max Nsite k, ?_⟩
  intro Nseed hFloor x
  have hN : N ≤ Nseed := (max_le_iff.mp hFloor).1
  have hNsite : Nsite ≤ Nseed := le_trans (le_max_left Nsite k) (max_le_iff.mp hFloor).2
  have hk : k ≤ Nseed := le_trans (le_max_right Nsite k) (max_le_iff.mp hFloor).2
  have hkcore : kcore ≤ Nseed := le_trans (le_max_left kcore Nexc) hk
  have hNexcSeed : Nexc ≤ Nseed := le_trans (le_max_right kcore Nexc) hk
  have hSeedFloor : max N Nsite ≤ Nseed := max_le_iff.mpr ⟨hN, hNsite⟩
  rcases hCaps Nseed hSeedFloor with ⟨hSeed, hCapsAt⟩
  rcases hCapsAt x with ⟨_hSiteAtPQuarter, hStencil, hFastSample, hFastData,
    _hExternalRate, _hWeightedRate, hFastLineNorm, hCarrier⟩
  have hSiteCore := hCoreAt Nseed (max_le_iff.mpr ⟨hN, hkcore⟩) x
  have hSiteCore' : UVSectionLongNativeSiteBudget (s8DatumOfTuple S x)
      (p.val / 16) C.Msite
      (p.val / 16 + 2 * (tRoot * (4 * Real.exp 4)) + 2 * (p.val / 32)) C.Bsite := by
    have hRateEq : p.val / 16 + 2 * (tRoot * (4 * Real.exp 4)) +
        2 * (p.val / 32) = p.val / 16 +
          2 * ((S.ρ * Real.sqrt (S.s.val / 2) * (4 * C.extBound)) *
            (4 * Real.exp 4)) + 2 * (p.val / 32) := by
      dsimp [tRoot]
      ring
    rw [hRateEq]
    exact hSiteCore
  have hDenAt : ENNReal.ofReal (1 / 2 : ℝ) ≤
      1 - 4 * (ENNReal.ofReal
        (Gline) * ENNReal.ofReal
          (C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β) /
        ENNReal.ofReal v) := by
    have hDenβ' := hDenβ
    have hProduct : ENNReal.ofReal (C.Bsite * Gline) *
        ENNReal.ofReal (coefficientRgMovingScale S.Cd.val S.cd.val β) =
      ENNReal.ofReal Gline * ENNReal.ofReal
        (C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg C.hBsite.le hGline)]
      rw [← ENNReal.ofReal_mul hGline]
      congr 1
      ring
    rw [hProduct] at hDenβ'
    exact hDenβ'
  let jd := s8DatumOfTuple S x
  have hControls := s8SelectedOmissionReserveControls_of_diagonalAt
    S p C.extBound hGuards hDiagonalAt jd
  rcases hControls with
    ⟨R, κ', s', Cint, Cgram, κ, scale, c₁, cΓ, κ₀, κ₁,
      hInverse, hShellLong, hShellDiag, hScaleOne, _hκ₀Nonneg, _hκ₁Nonneg,
      hCoeffZero, hCoeffOne, hSmall, hRadius, hColumnRaw⟩
  have hColumn : uvExternalL1 jd.T (S.P.cut jd.i) jd.G.twist *
      uvReceivingColumnConst c₁ scale κ₀ κ₁ ≤ Abar := by
    simpa only [Abar] using hColumnRaw
  have hRow : S8ExceptionalRowPinCap jd.toPhysicalDatum Abar :=
    consultRow_of_mass (d := jd.toPhysicalDatum)
      (Arow := Abar) (c₁ := c₁) (scale := scale) (κ₀ := κ₀) (κ₁ := κ₁)
      (R := R) (κ' := κ') (s' := s') (Cint := Cint) (Cgram := Cgram)
      (κ := κ) (cΓ := cΓ) hAbar hInverse (Classical.choice hShellLong)
      (Classical.choice hShellDiag) hScaleOne hCoeffZero hCoeffOne hSmall hRadius hColumn
  let δ : ℝ := coefficientRgMovingScale S.Cd.val S.cd.val β
  have hTuplePin := consultTuplePin_of_mass S p N lo hlo C x tRoot htRoot hSeed
    hSiteCore' hStencil hFastSample hFastData hFastLineNorm hCarrier
    (by simpa only [Gline, δ, v] using hDenAt)
  let KPin : ℝ := 2 * C.legBound / tRoot
  let Bpin : ℕ → ℝ := fun _ => KPin *
    (C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β)
  have hScaleCoeff : Ksize * (Abar / tRoot) = KPin * C.Bsite := by
    dsimp [Ksize, KPin]
    field_simp [ne_of_gt htRoot, ne_of_gt hAbar]
  have hConst : ∀ m, Bpin m * (Abar / tRoot)^(m+1) =
      Ksize * coefficientRgMovingScale S.Cd.val S.cd.val β *
        (Abar / tRoot)^(m+2) := by
    intro m
    calc
      Bpin m * (Abar / tRoot)^(m+1) =
          KPin * C.Bsite * coefficientRgMovingScale S.Cd.val S.cd.val β *
            (Abar / tRoot)^(m+1) := by dsimp [Bpin]; ring
      _ = (Ksize * (Abar / tRoot)) *
          coefficientRgMovingScale S.Cd.val S.cd.val β *
            (Abar / tRoot)^(m+1) := by rw [hScaleCoeff.symm]
      _ = Ksize * coefficientRgMovingScale S.Cd.val S.cd.val β *
          (Abar / tRoot)^(m+2) := by rw [pow_succ]; ring
  have hProfile := consultProfile_of_mass S x
    (η := η) (Arow := Abar) (t := tRoot)
    (K := Ksize) (δ := coefficientRgMovingScale S.Cd.val S.cd.val β) Bpin
    hAbar htRoot hRow hTuplePin hConst
  have hSeedThreshold : (4 * rate^2 * (S.s.val / 2)) /
      (η^2 * F.D.cstar^2) ≤ (Nseed : ℝ) :=
    hNexc.trans (by exact_mod_cast hNexcSeed)
  have hReserve := selectedOmissionExceptionalReserve_pointwise_of_scaleFloor
    S Nseed hη hRate hSeedThreshold β x
  have hProfile' : S8ExceptionalReceiverProfile S β Nseed η Abar tRoot Ksize δ x := by
    simpa only [δ] using hProfile
  simpa only [η, Abar, tRoot, Ksize, δ] using ⟨hProfile', hReserve⟩

theorem uvSectionS8Y102Inputs_of_carrierClosed_withMassProfile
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
    :
    ∃ (Nsite : ℝ → ℕ) (rate : {x : ℝ // 0 < x}) (budget : ℝ≥0)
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
  have hDiagonalAtC : S8SelectedLongNativeCapsDiagonalAt S p.val C.extBound := by
    rw [hCext]
    exact hDiagonalAt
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
  have hKsize : 0 ≤ 2 * C.legBound * C.Bsite / Abar := by
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) C.hLegBound) C.hBsite.le) hAbar.le
  let Ksize : ℝ := 2 * C.legBound * C.Bsite / Abar
  have hExceptionalRaw := consultSelectedProfileAndReserve_afterFloor_of_mass
    S p N lo hlo C hGuards hDiagonalAtC (rate := rate.val) rate.property.le
  have hExceptional' : ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.D.slice β).betaRange,
        ∃ k : ℕ, ∀ Nseed : ℕ, max N k ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8ExceptionalReceiverProfile S β Nseed (p.val / 16) Abar tRoot Ksize
              (coefficientRgMovingScale S.Cd.val S.cd.val β) x ∧
            S8ExceptionalReceiverReserve S β Nseed (p.val / 16) rate.val x := by
    filter_upwards [hExceptionalRaw] with β hβ
    intro hβrange
    rcases hβ hβrange with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    intro Nseed hFloor x
    rcases hk Nseed hFloor x with ⟨hProfile, hReserve⟩
    have hProfile' : S8ExceptionalReceiverProfile S β Nseed (p.val / 16)
        Abar tRoot Ksize (coefficientRgMovingScale S.Cd.val S.cd.val β) x := by
      simpa only [Abar, Ksize, ← htRootEq] using hProfile
    have hReserve' : S8ExceptionalReceiverReserve S β Nseed (p.val / 16)
        rateValue x := by
      simpa only [rate] using hReserve
    exact ⟨hProfile', hReserve'⟩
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
          S8ExceptionalReceiverProfile S β Nseed η Abar tRoot Ksize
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
      simpa only [η, Ksize, Abar, rateValue] using ⟨hProfile, hReserve⟩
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
    have hLongReserve := s8SelectedOmissionLongReserve_of_receiver S x
      (min_le_right (p.val / 4) (S.κ.val * Real.sqrt (2 * S.H.val)))
    have hSizeProfile : S8ExceptionalReceiverProfile S β Nseed η Abar tRoot
        Ksize (coefficientRgMovingScale S.Cd.val S.cd.val β) x :=
      hExceptionalProfile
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

