-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonRunningPrice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonInverse

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 Packet8NativeTrajectoryAt
open scoped ENNReal NNReal

local instance comparisonRunningDiagonalOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Price the ordinary ceiling and running allowance together. The running
Wick rows, response and diagonal comparison then use one cold event and
the same selected trajectory. -/
theorem s8Stopped_runningAndDiagonalRows_of_selectedCommonShell
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hMarked : S8SelectedPositiveMarkedRadius S) (C : JetFlowConstants)
    (hκS : C.κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ)
    {K I lo Cp cPlanar L : ℝ} (hH : 1 ≤ S.H.val) (hI : 1 ≤ I)
    (hInvCap : 16 * S.support.val ≤ I) (hlo : 0 < lo) (hCp : 0 < Cp)
    (hK : C.κ ≤ K) (hL : 0 ≤ L)
    (hCost : lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar ≤ C.cΓ) :
    ∃ b B R Mwind cDiag : ℝ,
      ∃ (radius rDiag : Finset CoefficientRgEdge → NNReal) (rResponse : Finset CoefficientRgEdge → ℝ),
      0 < b ∧ 0 < B ∧ 0 < R ∧ 0 ≤ Mwind ∧ 0 < cDiag ∧ L * b ≤ 1 / 8 ∧
      C.c₁ / C.cΓ * b ≤ 1 / 4 ∧ (∀ E, 0 < rDiag E ∧ rDiag E ≤ radius E) ∧
      (∀ E, 0 < radius E) ∧ (∀ E, 0 < rResponse E) ∧
    ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    let A := movingNativeChart (S.P.O p.i p.y)
    let s := infraredScale T.native.shell
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    T.IsMatched → (∀ j, |T.normalization.z j| ≤ 1 / 192) →
    (∀ j, SourceRGShellBounds T.native j K C.c₁ cPlanar (T.shells j)) →
    (∀ j (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing T.native (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K (s j) z ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
    (∀ j, (V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b) →
    ‖A.A.symm.toContinuousLinearMap‖ ≤ I ∧ ‖jetAdaptedMomentumInverse T.native‖ ≤ I ∧
    (∀ j, (∀ E n α x, ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun Y => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField (F := E) j Y n α x) q 0 (radius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ) ^ j * B) ∧
    (∀ j E (r : NNReal), SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) C.ρ (s j) (T.prescription.normalization j) r) ∧
    ∀ E : Finset CoefficientRgEdge, ∃ Φ : CoefficientRgFiniteSourceFunctional E,
      Φ.ultraviolet = T.uvSource ∧ Φ.scaleTerm = T.shellSource ∧ Φ.limit = T.sourceLimit ∧
      Φ.smallerRadius = rResponse E ∧ Φ.tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹ ∧
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * rResponse E →
        AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2 ∧
          ∀ j, AnalyticAt ℂ (T.shellSource (E := E) j) X) ∧
      (∀ (selected : Fin 2 → Fin p.G.modes),
        PhysicalT3TerminalGeometry p.G A (PhysicalT2BulkHistory.state A T.compensated)
          selected p.frame.J lo (2 * lo) →
        nativeWindingThreshold S.H.val E ≤ p.T.scale →
        ∀ j < p.frame.J, ∀ X : CoefficientRgFiniteSource E, ‖X‖ < rDiag E →
          ‖T.twoSlotDiag p.G j X - T.shellSource j X‖ ≤
            Mwind * dyadicSourceTerm (1 / 2) cDiag ((p.T.scale : ℝ) * A.shell.dStar.val) j) := by
  obtain ⟨L₀, cDiag, factor, hL₀, hcDiag, hFactor, hDiag⟩ :=
    s8Stopped_comparisonDiagonal_of_preparedOrdinary_afterFactor
      hH (C.κ_pos.trans_le hK) hI hlo hCp C hCost hK hMarked
  obtain ⟨b, B, hb, hB, hLine, hOrd, hRunSmall, hDiagSmall, hCombined⟩ :=
    s8Stopped_comparisonRunningPrices_of_diagonalFactor S C hCp hL hFactor.le
  obtain ⟨R, radius, rResponse, hR, hRadius, _, hPack, hResponse, hRun⟩ :=
    s8Stopped_runningRows_of_sampledShell_and_ordinaryCeiling
      hShort hG hMarked C hκS hρS hCp hb.le hB hOrd hRunSmall
  obtain ⟨rDiag, hrDiag, hDiag⟩ :=
    hDiag hR hB.le hb.le hOrd hDiagSmall hCombined radius hRadius hPack
  let Mwind := (10 + 12 * L₀) * (S.s.val / 2 * B)
  have hMwind : 0 ≤ Mwind := by dsimp only [Mwind]; positivity [S.s.property]
  refine ⟨b, B, R, Mwind, cDiag, radius, rDiag, rResponse, hb, hB, hR,
    hMwind, hcDiag, hLine, hOrd, hrDiag, hRadius, hResponse, ?_⟩
  filter_upwards [hRun, hDiag] with β hRun hDiag
  intro Nseed p hm critical T A s V hMatched hRatios hShell hPoint hNorm
  obtain ⟨hInvA, hInvD⟩ := s8Stopped_memberInverse_le_of_support S.P p.i p.y
  have hInvA' : ‖A.A.symm.toContinuousLinearMap‖ ≤ I := hInvA.trans (by
    linarith only [hInvCap, S.support.property])
  have hInvD' : ‖jetAdaptedMomentumInverse T.native‖ ≤ I := hInvD.trans hInvCap
  have hGram : cPlanar ≤ C.cΓ :=
    (show cPlanar ≤ lastMode_physicalShellGramCost S.H.val I lo C.c₁ cPlanar from le_max_left ..).trans hCost
  have hShell' j := (lastMode_sourceShellBounds_weakenWeight C.κ_pos.le hK (hShell j)).gram_mono hGram
  have hPoint' j l m z := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg
      (s j * ‖rgIntegerDisplacement z‖)))) (norm_nonneg _)).trans (hPoint j l m z)
  obtain ⟨hRunning, hWick, hResponse⟩ := hRun p hm critical hRatios hShell' hPoint' hNorm
  refine ⟨hInvA', hInvD', hRunning, hWick, ?_⟩
  intro E
  obtain ⟨Φ, hUV, hScale, hLimit, hRad, hTail, hAnalytic⟩ := hResponse E
  refine ⟨Φ, hUV, hScale, hLimit, hRad, hTail, hAnalytic, ?_⟩
  intro selected hGeo hSize j hj
  exact (hDiag p hm critical hMatched hInvD' selected hGeo hRunning hNorm
    j hj (hShell j) (hPoint j) E hSize).1

end TiltedIsing.Impl.RG.Packet3
