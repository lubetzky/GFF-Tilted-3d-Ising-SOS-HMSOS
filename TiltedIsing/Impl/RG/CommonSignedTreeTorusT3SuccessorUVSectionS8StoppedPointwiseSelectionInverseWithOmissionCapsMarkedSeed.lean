-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceComparisonSelectionInverseMarkedSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportTrialScale
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSourcedPrefixCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Receiver
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Entry
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSelectorCap

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal

local notation "Pos" => {x : ℝ // 0 < x}

/-- Choose the stopped comparison with the ratio cap and the ′
pressure bound on the spatial weight of the same member. -/
theorem s8Selection_exists_withStoppedComparisonInverseAndPointwiseShellsAndOmissionCapsAndMarkedSeedAndDegreeFloor
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hW : Nonempty W.weights) (hL : FreeLiquidLawExistenceInput)
    (hP : HoneycombTorusParitySignInput) (hbulk : WeightedBulkLocalStatisticsInput)
    (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F W) (extraScale : Pos → Pos → Pos)
    (H : Pos) (hHOne : 1 ≤ H.val) (hShape : F.D.shapeConstant ≤ H.val) (degreeFloor : Pos → Pos → Pos → Pos → ℝ) :
    ∃ (S : S8Selection F W) (p ext : Pos) (lo I c₁ cΓ C a : ℝ) (Cflow : JetFlowConstants), ∃ (N : ℕ) (budget : ℝ≥0) (rate : Pos) (hlo : 0 < lo)
      (hFree : ∀ i : W.weights, p.val ≤ freeDimerPressure i.val),
      S.H = H ∧ S.A.val = S.floorRate.val * Real.sqrt S.s.val ∧
      S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4 ∧ S.A.val ≤ p.val / 16 ∧
      extension.Result S ∧ S8SelectedPositiveMarkedRadius S ∧ S8SelectedMarkedSeed S ∧
      S8SelectedReceiverGuards S p ∧ S8SelectedShortCaps S a p.val ∧
      max 2 (degreeFloor S.support ⟨Cflow.κ, Cflow.κ_pos⟩
        ⟨Cflow.c₁, Cflow.c₁_pos⟩ ⟨Cflow.cΓ, Cflow.cΓ_pos⟩) ≤ Cflow.ρ ∧
      50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ) ≤ Cflow.ρ ∧
      S8SelectedExplicitComparisonCaps S hL hP p hlo ext.property
        (zero_lt_one.trans_le Cflow.rho_ge_one) hFree ∧
      S8SelectedSourcedPrefixScaleCaps S hL hP p ∧
      S.s.val ≤ (s8StoppedScalarSupportScale S.support).val ∧
      S.s.val ≤ (extraScale S.support p).val ∧
      S8SelectedStoppedPreflight S hL hP p lo hlo ∧ S8SelectedStoppedSampledReserveAt S lo I Cflow ∧
      1 ≤ I ∧ 16 * S.support.val ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧ S8SelectedNativeComparison S lo I c₁ cΓ ∧
      0 < C ∧ (S8SelectedCausalMatch S C ∧ S8SelectedCausalMatchExactScale S C) ∧ S8SelectedLongNativeCaps S p.val ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * p.val / 32) * F.D.c₀ ∧
      (∃ e K Cp : ℝ, 0 < e ∧ Cflow.κ ≤ K ∧ 0 < Cp ∧
        ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
          {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d),
        T.support = S.support.val → T.scale = S.s →
        (∀ j, |T.normalization.z j| ≤ e) →
        ∀ j (l m : JetLeg) (z : ℤ × ℤ),
          ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
            jetKernelOneStepLineWeight K (infraredScale T.native.shell j) z ≤
            Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order))) ∧
      (∀ n ≥ N, LongPrincipalInput S.P (fun β (x : S8ReceiverTuple S n β) => x.p.T)
        (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd rate budget ∧
        S8PhysicalEntryWithPrincipal S n budget rate ∧ S8NativeSectionReceiver S n) := by
  have hRunning (sp : Pos) := Packet8NativeTrajectoryAt.runningShellCaps_of_supportBound sp.val sp.property
  choose capRunning eRunning κRunning ciRunning cgRunning Cp hCapRunning heRunning hκRunning
    _ _ hCp hRunning using hRunning
  let cap (support p : Pos) : Pos :=
    ⟨min (s8SourcedPrefixScaleCap F W hL hP support p).val
      (min (s8StoppedScalarSupportScale support).val
        (min (extraScale support p).val (capRunning support))),
      lt_min (s8SourcedPrefixScaleCap F W hL hP support p).property
        (lt_min (s8StoppedScalarSupportScale support).property
          (lt_min (extraScale support p).property (hCapRunning support)))⟩
  have hWitnesses (sp : Pos) := s8PrincipalShell_beforeFloor F (W := W) sp.property
  choose κShell Ci Cg hκShell hCi hCg hShell using hWitnesses
  have hCaps (sp E p ρ : Pos) :=
    uvLongPrincipal_memberScalarMargins_of_exteriorCap sp.property E.property (hCg sp)
      ρ.property (show 0 < p.val / 16 by positivity [p.property]) p.property
  choose principalCap hPrincipalCap hMargins using hCaps
  let ratioCap (ρ : Pos) : Pos :=
    ⟨((3 / 4 : ℝ) / ρ.val) ^ 2, pow_pos (div_pos (by norm_num) ρ.property) _⟩
  let shellRate (sp : Pos) : Pos :=
    ⟨min (κShell sp) (κRunning sp), lt_min (hκShell sp) (hκRunning sp)⟩
  obtain ⟨S, _, a, p, ext, hp, hext, hFree, hA, hExtension, hMarked, hMarkedSeed, hs,
    hLongNative, hShort, hScale, hCap, ha, haShell, hChartRate, hRateEq, hcd, hcdp, hH, hMass, hExp,
    ⟨⟨lo, I, ci, cg, hlo, hI, hInvCap, hci, hcg, hStopped, hNative,
      ⟨Cflow, hDegree, hNativeDegree, hCmp, hSampled⟩⟩, ⟨C, hC, hMatch, hExact⟩⟩, hReceiver⟩ :=
    s8Selection_exists_equalChartHalves_withComparisonInverseGuardAndMarkedSeedAndDegreeFloor
      F hF W hL hP hbulk hBrouwer hPrinted extension cap H hShape degreeFloor shellRate
      (fun sp E p ρ => ⟨min (principalCap sp E p ρ) (ratioCap ρ).val,
        lt_min (hPrincipalCap sp E p ρ) (ratioCap ρ).property⟩)
  have hsPrefix : S.s.val ≤ (s8SourcedPrefixScaleCap F W hL hP S.support ⟨p, hp⟩).val :=
    hs.trans (min_le_left ..)
  have hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
  have hsJoint := hScale.trans (hCap hρ)
  have hsRatio : S.s.val ≤ (ratioCap ⟨S.ρ, hρ⟩).val := hsJoint.trans (min_le_right ..)
  have hRoot : Real.sqrt (S.s.val / 2) ≤ (3 / 4 : ℝ) / S.ρ :=
    (Real.sqrt_le_sqrt (half_le_self S.s.property.le)).trans
      ((Real.sqrt_le_sqrt hsRatio).trans_eq (Real.sqrt_sq (by positivity)))
  have hRatio : S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hρ).mp hRoot
  obtain ⟨hLoss, hGram, hArity⟩ :=
    hMargins S.support ⟨ext, hext⟩ ⟨p, hp⟩ ⟨S.ρ, hρ⟩ S.P hMass (hsJoint.trans (min_le_left ..))
  let rate : Pos := ⟨a / (2 * Real.sqrt (24 * H.val)), by positivity [H.property]⟩
  have hShellAt := hShell S.support (H := S.H.val) (Cd := S.Cd.val) (Y := S.Y)
    (planeExponent := S.κ.val) (planeSpace := S.κ.val) (planeDecay := S.decay.val)
    (planeρ := S.ρ) (planeRadius := S.radius.val) (planeAmplitude := S.amp.val)
    (planeBudgetCap := S.cm.val) S.floorRate.property S.cd.property S.P
  obtain ⟨i⟩ := hW
  have hComparison := hCmp ⟨i⟩
  have hPressureA : S.A.val ≤ p / 16 := by
    calc
      S.A.val ≤ (p / 48) / 2 :=
        hComparison.spatial.trans (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num))
      _ ≤ p / 16 := by linarith only [hp]
  obtain ⟨N, budget, hbudget, hPrincipal⟩ :=
    s8LongPrincipal_of_certifiedScalarMargins F S.P (η := p / 16) (a := a)
      (κ := S.κ.val) (ρ := S.ρ) (rate := rate.val) hL hP
      S.support.property (hCi S.support) (hCg S.support)
      S.H.property (by simpa only [hH] using hShape)
      S.Cd.property S.cd.property hcd hcdp hp hFree (by positivity) le_rfl ha S.κ.property.le hρ
      (by simpa only [hH] using hChartRate)
      (by simpa only [rate, hH] using hRateEq.le)
      hShellAt (hExp i).1 (hExp i).2 (haShell.trans (min_le_left ..)) hLoss hGram hArity
  obtain ⟨Nframe, hNframe, hFrame⟩ :=
    s8NativeSectionReceiver_afterFloor_of_selectedGuards S ⟨p, hp⟩ N hReceiver
  have hRateBound : Cflow.κ ≤ κRunning S.support := by
    obtain ⟨_, _, _, _, _, _, _, hCalcRate, _⟩ := hSampled
    have hShapeRoot : 1 ≤ Real.sqrt (48 * H.val ^ 2) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).2
      nlinarith only [hHOne, sq_nonneg (H.val - 1)]
    have hκa := (le_mul_of_one_le_right S.κ.property.le hShapeRoot).trans hChartRate
    have hA := haShell.trans (min_le_right (κShell S.support) (κRunning S.support))
    linarith only [hCalcRate, hκa, hA, ha.le]
  have hRunningScale : S.s.val ≤ capRunning S.support :=
    ((hs.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
  refine ⟨S, ⟨p, hp⟩, ⟨ext, hext⟩, lo, I, ci, cg, C, a, Cflow, Nframe, ⟨budget, hbudget.le⟩,
    rate, hlo, hFree, hH, hA, hRatio, hPressureA, hExtension, hMarked, hMarkedSeed, hReceiver, hShort, hDegree, hNativeDegree,
    hComparison, ⟨hsPrefix.trans (min_le_left ..),
      (hsPrefix.trans (min_le_right ..)).trans (min_le_left ..),
      (hsPrefix.trans (min_le_right ..)).trans (min_le_right ..)⟩,
    (hs.trans (min_le_right ..)).trans (min_le_left ..),
    ((hs.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..), hStopped, hSampled, hI, hInvCap, hci, hcg, hNative, hC, ⟨hMatch, hExact⟩,
    hLongNative, hcd, hcdp, ?_, ?_⟩
  · refine ⟨eRunning S.support, κRunning S.support, Cp S.support,
      heRunning _, hRateBound, hCp _, ?_⟩
    intro β x y hb hx w d T hSupport hScale hZ j l m z
    have hCap : T.scale.val ≤ capRunning S.support := hScale.symm ▸ hRunningScale
    have hPoint := (hRunning S.support T hSupport hCap hZ false j).2 (l, z) (m, 0)
    simpa only [Bool.false_eq_true, ite_false, sub_zero, sourceRGPairing, sourceRGShellPairing]
      using hPoint
  intro n hn
  have hAt := s8Input_of_jointMember S n (hPrincipal n (hNframe.trans hn))
  exact ⟨hAt, s8PhysicalEntry_with_principal S n _ rate hAt, hFrame n hn⟩

/-- Use a degree floor fixed before choosing the support and spatial weight. -/
theorem s8Selection_exists_withStoppedComparisonInverseAndPointwiseShellsAndOmissionCapsAndMarkedSeed
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hW : Nonempty W.weights) (hL : FreeLiquidLawExistenceInput)
    (hP : HoneycombTorusParitySignInput) (hbulk : WeightedBulkLocalStatisticsInput)
    (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F W) (extraScale : Pos → Pos → Pos)
    (H : Pos) (hHOne : 1 ≤ H.val) (hShape : F.D.shapeConstant ≤ H.val) (ρMin : Pos) (hρMin : 2 ≤ ρMin.val) :
    ∃ (S : S8Selection F W) (p ext : Pos) (lo I c₁ cΓ C a : ℝ) (Cflow : JetFlowConstants), ∃ (N : ℕ) (budget : ℝ≥0) (rate : Pos) (hlo : 0 < lo)
      (hFree : ∀ i : W.weights, p.val ≤ freeDimerPressure i.val),
      S.H = H ∧ S.A.val = S.floorRate.val * Real.sqrt S.s.val ∧
      S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4 ∧ S.A.val ≤ p.val / 16 ∧
      extension.Result S ∧ S8SelectedPositiveMarkedRadius S ∧ S8SelectedMarkedSeed S ∧
      S8SelectedReceiverGuards S p ∧ S8SelectedShortCaps S a p.val ∧
      ρMin.val ≤ Cflow.ρ ∧
      50 * Real.sqrt (lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ) ≤ Cflow.ρ ∧
      S8SelectedExplicitComparisonCaps S hL hP p hlo ext.property
        (zero_lt_one.trans_le Cflow.rho_ge_one) hFree ∧
      S8SelectedSourcedPrefixScaleCaps S hL hP p ∧
      S.s.val ≤ (s8StoppedScalarSupportScale S.support).val ∧
      S.s.val ≤ (extraScale S.support p).val ∧
      S8SelectedStoppedPreflight S hL hP p lo hlo ∧ S8SelectedStoppedSampledReserveAt S lo I Cflow ∧
      1 ≤ I ∧ 16 * S.support.val ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧ S8SelectedNativeComparison S lo I c₁ cΓ ∧
      0 < C ∧ S8SelectedCausalMatch S C ∧ S8SelectedLongNativeCaps S p.val ∧
      S.cd.val ≤ F.D.c₀ ∧ S.cd.val ≤ (3 * p.val / 32) * F.D.c₀ ∧
      (∃ e K Cp : ℝ, 0 < e ∧ Cflow.κ ≤ K ∧ 0 < Cp ∧
        ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
          {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d),
        T.support = S.support.val → T.scale = S.s →
        (∀ j, |T.normalization.z j| ≤ e) →
        ∀ j (l m : JetLeg) (z : ℤ × ℤ),
          ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
            jetKernelOneStepLineWeight K (infraredScale T.native.shell j) z ≤
            Cp * (infraredScale T.native.shell j) ^ (1 + (l.2.order + m.2.order))) ∧
      (∀ n ≥ N, LongPrincipalInput S.P (fun β (x : S8ReceiverTuple S n β) => x.p.T)
        (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd rate budget ∧
        S8PhysicalEntryWithPrincipal S n budget rate ∧ S8NativeSectionReceiver S n) := by
  obtain ⟨S, p, ext, lo, I, c₁, cΓ, C, a, Cflow, N, budget, rate, hlo, hFree,
      hH, hA, hRatio, hPressure, hExt, hMarked, hSeed, hGuards, hShort, hDegree, hGram,
      hCmp, hPrefix, hScalar, hExtra, hStop, hSampled, hI, hInv, hc₁, hcΓ, hNative,
      hC, ⟨hMatch, _⟩, hLong, hcd, hcdp, hPoint, hEntry⟩ :=
    s8Selection_exists_withStoppedComparisonInverseAndPointwiseShellsAndOmissionCapsAndMarkedSeedAndDegreeFloor
      F hF W hW hL hP hbulk hBrouwer hPrinted extension extraScale H hHOne hShape
      (fun _ _ _ _ => ρMin.val)
  rw [max_eq_right hρMin] at hDegree
  exact ⟨S, p, ext, lo, I, c₁, cΓ, C, a, Cflow, N, budget, rate, hlo, hFree,
    hH, hA, hRatio, hPressure, hExt, hMarked, hSeed, hGuards, hShort, hDegree, hGram,
    hCmp, hPrefix, hScalar, hExtra, hStop, hSampled, hI, hInv, hc₁, hcΓ, hNative,
    hC, hMatch, hLong, hcd, hcdp, hPoint, hEntry⟩

end TiltedIsing.Impl.RG.Packet3
