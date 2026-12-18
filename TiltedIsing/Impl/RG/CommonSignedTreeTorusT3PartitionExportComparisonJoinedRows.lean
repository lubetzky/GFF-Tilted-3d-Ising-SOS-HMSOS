-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonOrdinaryPayload
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonSourcedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonAnalyticRows
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach ENNReal NNReal

local instance comparisonJoinedRowsOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Assemble the rows on the initializer's frame. The sourced recursion uses
the ordinary witnesses from the initializer and their decoded wider
periodization. The scalar comparison uses the same trajectory and UV
coordinate. -/
theorem s8Stopped_comparisonRows_of_initializedPrefixes_and_diagonal
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates) {E : Finset CoefficientRgEdge}
    (B : CoefficientRgFiniteSourceFunctional E) (rUV : ℝ) (C : JetFlowConstants)
    {κ κWide b bulkError Aerr Mterm L M Bsource Berr r rChart rResponse rDiag
      c rateOrd rateSource cDiag Mwind Kshell cPlanar Cp : ℝ} (Rwick : NNReal)
    (hκ : 0 < κ) (hκWide : κ ≤ κWide) (hWideRate : κWide ≤ C.κ)
    (hBulk : 0 ≤ bulkError) (hErr : Bsource ≤ Berr) (hBerr : 0 ≤ Berr)
    (hcOrd : c ≤ rateOrd) (hcSource : c ≤ rateSource) (hcDiag : c ≤ cDiag)
    (hChartSource : rChart ≤ r) (hChartDiag : rChart ≤ rDiag)
    (hChartResponse : rChart ≤ 2 * rResponse) (hMwind : 0 ≤ Mwind) :
    let T := p.toNativeTrajectory hm critical
    let A := movingNativeChart (S.P.O p.i p.y)
    let u := PhysicalT2BulkHistory.state A T.compensated
    let Γ := torusFirstStepModePeriodLattice p.T
    let s := infraredScale T.native.shell
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      (S.P.O p.i p.y) (S.P.cut p.i) rUV p.G.sites E
    let project j := ExteriorAlgebra.map (p.G.projection T.native j)
    let wave (l : JetLeg) z := finiteVolumeBBFSiteField Γ (p.G.flavorTwist T.native)
      (finiteVolumeBBFGridField Γ p.G.grid) l.1 l.2 z
    let aug X j := grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV X) j)
    let prep X j := physicalT3NativeRegularPrepared p.G A u (UV X) j
    let χ := canonicalLegCharacter (p.G.flavorTwist T.native)
    let row (X : CoefficientRgFiniteSource E) j : SourcedJetRows Γ := fun n a z =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ (z i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype)
          (fun n => sourceRGSourceFieldDifference T.native T.shells T.prescription
            T.compensated T.sourceField j X (n + 2)) n a z
    let J := p.frame.J
    let δ := coefficientRgMovingScale S.Cd S.cd β
    let wind := (p.T.scale : ℝ) * A.shell.dStar.val
    let ordinary := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    let native := T.native
    let q (hV : ∀ j, (ordinary j).FiniteAt κ C.ρ (s j)) j :=
      p.G.periodize native hκ.le (zero_lt_one.trans_le C.rho_ge_one) j (ordinary j) (hV j)
    let SourceRows := fun
        (Q Qplane : ℕ → FiniteVolumeJetChart Γ) =>
      ∀ X, ‖X‖ ≤ r → GrassmannEven (UV 0) ∧ GrassmannEven (UV X) ∧
      ∃ P chart : ℕ → SourcedJetChart Γ, ∀ j ≤ J,
        sourcedJetChartDecode Γ (stoppedSourceSites p.T E) 2 κ C.ρ (s j) (P j) = row X j ∧
        ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M ∧ aug 0 j ≠ 0 ∧ aug X j ≠ 0 ∧
        stoppedS8ChartSupport Γ (stoppedSourceSites p.T E) κ C.ρ (s j) (chart j) ∧
        project j (prep X j - prep 0 j) =
          project j (sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ C.ρ (s j)
            (2 * p.G.modes) wave (chart j)) ∧
        L * max ‖Q j‖ ‖Qplane j‖ + L * s j ^ 2 * max ‖chart j‖ ‖P j‖ ≤ 1 ∧
        ‖chart j - P j‖ ≤ (7 / 3 : ℝ) ^ j *
          (Bsource * Real.exp (-rateSource * Real.sqrt ((p.T.scale : ℝ) * s j)))
    S.s.val ≤ 1 →
    L * (2 * b) + L * s 0 ^ 2 * (M + Berr) ≤ 1 / 2 →
    Aerr * δ ≤ min b bulkError →
    (∃ (hV : ∀ j, (ordinary j).FiniteAt κ C.ρ (s j)) (Q : ℕ → FiniteVolumeJetChart Γ),
      (∀ j ≤ J, (WitnessGridChartBalanced (Q j) ∧
        project j (prep 0 j) = project j (p.G.read native κ C.ρ j (Q j))) ∧
        ‖Q j - q hV j‖ ≤ Aerr * δ * Real.exp (-rateOrd * Real.sqrt ((p.T.scale : ℝ) * s j)) ∧
        max ‖Q j‖ ‖q hV j‖ ≤ b + Aerr * δ) ∧
      (∀ j, (ordinary j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b) ∧
      ‖Q J‖ ≤ Mterm * δ) →
    (∀ j, SourceRGShellBounds native j Kshell C.c₁ cPlanar (T.shells j)) →
    (∀ j (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing native (T.shells j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight Kshell (s j) z ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
    (∀ j, |T.normalization.z j| ≤ 1 / 192) →
    (∀ j, SourceRGOrdinaryWickWordBudget (sourceRGPairing native T.shells j)
      (T.runningSourceInput j E) C.ρ (s j) (T.prescription.normalization j) Rwick) →
    (∀ (Q Qplane : ℕ → FiniteVolumeJetChart Γ),
      (∀ j ≤ J, max ‖Q j‖ ‖Qplane j‖ ≤ b + Aerr * δ) →
      ∀ (hWide : ∀ j, (ordinary j).FiniteAt κWide C.ρ (s j)),
      let Qwide j := p.G.periodize native (hκ.le.trans hκWide) (zero_lt_one.trans_le C.rho_ge_one)
        j (ordinary j) (hWide j)
      (∀ j < J,
        SourceRGShellBounds native j Kshell C.c₁ cPlanar (T.shells j) ∧
        (∀ (l m : JetLeg) (z : ℤ × ℤ),
          ‖(sourceRGShellPairing native (T.shells j)).value (l, z) (m, 0)‖ *
            jetKernelOneStepLineWeight Kshell (s j) z ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) ∧
        WitnessGridChartBalanced (Q j) ∧
        project j (prep 0 j) = project j (p.G.read native κ C.ρ j (Q j)) ∧
        ‖Q j - Qplane j‖ ≤ bulkError * Real.exp (-rateOrd * Real.sqrt ((p.T.scale : ℝ) * s j)) ∧
        finiteVolumeJetChartDecode Γ κ C.ρ (s j) (Qplane j) =
          finiteVolumeJetChartDecode Γ κWide C.ρ (s j) (Qwide j) ∧
        (ordinary j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b ∧
        |T.normalization.z (j + 1)| ≤ 1 / 192 ∧
        SourceRGOrdinaryWickWordBudget (sourceRGPairing native T.shells j)
          (T.runningSourceInput j E) C.ρ (s j) (T.prescription.normalization j) Rwick) →
      SourceRows Q Qplane) →
    B.ultraviolet = T.uvSource → B.scaleTerm = T.shellSource →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * rResponse →
      AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2 ∧
      ∀ j, AnalyticAt ℂ (T.shellSource (E := E) j) X) →
    (∀ j < J, ∀ X : CoefficientRgFiniteSource E, ‖X‖ < rDiag →
      ‖T.twoSlotDiag p.G j X - T.shellSource j X‖ ≤
        Mwind * dyadicSourceTerm (1 / 2) cDiag wind j) →
    ∃ (hV : ∀ j, (ordinary j).FiniteAt κ C.ρ (s j)) (Q : ℕ → FiniteVolumeJetChart Γ),
      let Qplane := q hV
      s 0 ≤ 1 ∧ (L * (2 * b) + L * s 0 ^ 2 * (M + Berr) ≤ 1 / 2) ∧
      (∀ j < J, max ‖Q j‖ ‖Qplane j‖ ≤ (2 * b) ∧
        ‖Q j - Qplane j‖ ≤ bulkError * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s j))) ∧
      (∀ j ≤ J, WitnessGridChartBalanced (Q j) ∧ project j (prep 0 j) =
        project j (p.G.read native κ C.ρ j (Q j))) ∧
      (∀ X, ‖X‖ ≤ rChart → GrassmannEven (UV X) ∧
        ∃ P chart : ℕ → SourcedJetChart Γ, ∀ j ≤ J,
          sourcedJetChartDecode Γ (stoppedSourceSites p.T E) 2 κ C.ρ (s j) (P j) =
            (fun n f x => (∏ i, χ (f i) (infraredTorusImageEquiv Γ (x i, 0))) *
              planarSourcedPeriodization Γ (fun _ b i => (χ (b i)).compAddMonoidHom Γ.subtype)
                (fun n => sourceRGSourceFieldDifference native T.shells T.prescription T.compensated
                  T.sourceField j X (n + 2)) n f x) ∧
          L * max ‖Q j‖ ‖Qplane j‖ + L * s j ^ 2 * max ‖chart j‖ ‖P j‖ ≤ 1 ∧
          ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M ∧ aug X j ≠ 0 ∧
          stoppedS8ChartSupport Γ (stoppedSourceSites p.T E) κ C.ρ (s j) (chart j) ∧
          project j (prep X j - prep 0 j) =
            project j (sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ C.ρ (s j)
              (2 * p.G.modes) wave (chart j)) ∧
          ‖chart j - P j‖ ≤ (7 / 3 : ℝ) ^ j *
            (Berr * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s j)))) ∧
      ‖Q J‖ ≤ Mterm * δ ∧
      B.ultraviolet = T.uvSource ∧
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * rResponse →
        AnalyticAt ℂ (T.uvSource (E := E)) X ∧
        ‖T.uvSource X‖ ≤ 2) ∧
      B.scaleTerm = T.shellSource ∧
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < rChart → AnalyticAt ℂ UV X ∧
        ∀ j < J, AnalyticAt ℂ (T.shellSource j) X) ∧
      (∀ j < J, ∀ X : CoefficientRgFiniteSource E, ‖X‖ < rChart →
        ‖T.twoSlotDiag p.G j X - T.shellSource j X‖ ≤
          Mwind * dyadicSourceTerm (1 / 2) c wind j) := by
  intro T A u Γ s UV project wave aug prep χ row J δ wind ordinary native q SourceRows
    hScale hHalf hCold hOrdinary hShellBounds hShellPoint hRatio hWick hSource hUV hShell hRun hDiag
  obtain ⟨hV, Q, hOrdinary, hNorm, hTerm⟩ := hOrdinary
  obtain ⟨hOrdMass, hRead, hTerm, hWide, hDecode⟩ :=
    s8Stopped_comparisonOrdinaryPayload_of_initializedPrefix p hm critical E rUV C hκ.le
      hκWide hWideRate hcOrd hBulk hCold hV Q (fun j => (hNorm j).trans_lt ENNReal.ofReal_lt_top) hOrdinary hTerm
  have hError (j : ℕ) (hj : j ≤ J) : ‖Q j - q hV j‖ ≤
      bulkError * Real.exp (-rateOrd * Real.sqrt ((p.T.scale : ℝ) * s j)) :=
    (hOrdinary j hj).2.1.trans (mul_le_mul_of_nonneg_right
      (hCold.trans (min_le_right ..)) (Real.exp_pos _).le)
  have hPrefix := hSource Q (q hV) (fun j hj => (hOrdinary j hj).2.2) hWide (fun j hj =>
    ⟨hShellBounds j, hShellPoint j, (hRead j hj.le).1, (hRead j hj.le).2,
      hError j hj.le, hDecode j hj.le, hNorm j, hRatio (j + 1), hWick j⟩)
  have hSourceRows :=
    s8Stopped_comparisonSourcedRows_of_preparedPrefix p hm critical E rUV
      hChartSource hcSource hErr hBerr Q (q hV) hPrefix
  have hAnalyticRows :=
    s8Stopped_comparisonAnalyticRows_of_runningResponse_and_diagonal p hm critical B
      (rUV := rUV) hChartResponse hChartDiag hcDiag hMwind hUV hShell hRun hDiag
  have hs : s 0 ≤ 1 := by
    change infraredScale T.native.shell 0 ≤ 1
    rw [T.nativeScale_zero_eq]
    change S.s.val / 2 ≤ 1
    linarith
  exact ⟨hV, Q, hs, hHalf, hOrdMass, hRead, hSourceRows, hTerm, hAnalyticRows⟩

end TiltedIsing.Impl.RG.Packet3
