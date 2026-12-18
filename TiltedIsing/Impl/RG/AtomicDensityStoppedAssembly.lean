-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityStoppedScaleCap
public import TiltedIsing.Impl.RG.AtomicDensityFromCalibrationOn
public import TiltedIsing.Impl.RG.StoppedRemergeNativeResponseOnAndTerminalCap
public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOn
import all TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsAlignmentOn
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import TiltedIsing.Impl.RG.AtomicStoppedCouplingDiscOn
import TiltedIsing.Impl.RG.DensitySampledSelectedBounds
import TiltedIsing.Impl.RG.StoppedReferenceAmplitudeOn
import TiltedIsing.Impl.RG.DensityPhysicalCarry

/-! # Sampled ordinary bounds and density assembly on the stopped run -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Metric Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal Topology

private theorem stoppedDensityChartAndCoupling
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hQuartic : Packet8AtomicQuarticOn P) {d : ℝ} (hd : 0 < d) :
    Packet8AtomicEventuallyOn P (fun A J =>
      ∃ i, A.trajectory.native = packet7C3SelectedChart P.hRun.selection.P i ∧
        |J.inverse A.trajectory.quarticLimit| < d) := by
  have hDisc := packet8_atomicStoppedCoupling_mem_commonDiscs_of_quarticOn P hQuartic
    (Ru := 1) (Rv := d) (by norm_num) hd
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  filter_upwards [hDisc, eventually_ge_atTop P.hRun.cutoff] with β₀ hDisc hCut
  intro hbase β hβ hb x y hx
  have hβRun : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hCut).trans hβ
  obtain ⟨i, hi⟩ := stopped_native_chart P.hRun β hβRun hb x y hx
  have hSame := (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q β₀ hβ hb hx).trans
    (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff hβRun hb hx).symm
  exact ⟨i, (congrArg Packet8NativeTrajectoryAt.native hSame).trans hi,
    by simpa using mem_ball_zero_iff.mp (hDisc hbase β hβ hb x y hx).2⟩

/-- Use the stopped member's linear C.3 history on the disc of the
sampled bulk estimates, evaluated at the stopped inverse coupling. -/
theorem packet8_atomicDensitySampledBulkBounds_on_stoppedSelection
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hScale : P.hRun.selection.s.val ≤ (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val)
    {cap : ℝ} (hcap : 0 < cap) :
    ∃ C : JetFlowConstants, C.κ ≤ cap ∧ 50 * Real.sqrt C.cΓ ≤ C.ρ ∧
      Packet8AtomicEventuallyOn P (fun A J =>
        let g := J.inverse A.trajectory.quarticLimit
        ∃ i, A.trajectory.native = packet7C3SelectedChart P.hRun.selection.P i ∧
          let D := packet7C3SelectedChart P.hRun.selection.P i
          let V := bulk D (selectedOrdinaryUVEndpoint P.hRun.selection.P i) g
          ∀ j,
            let σ := infraredScale D.shell j
            nativeDivisor D g j ≠ 0 ∧ ‖(nativeDivisor D g j)⁻¹‖ ≤ 17 / 16 ∧
            SourceRGShellBounds D j C.κ C.c₁ C.cΓ
              (criticalComplexShells D (nativeStepRatio D g) true j) ∧
            (V j).FiniteAt C.κ C.ρ σ ∧ (C.c₁ / C.cΓ) * ((V j).normAt C.κ C.ρ σ).toReal ≤ 1 / 2) := by
  let H := packet8Density_selectedLinearHistory_of_proposition10 P.hRun.support.val
    P.hRun.support.property hPrinted
  obtain ⟨r, M, hr, hM, hHistory⟩ := H.choose_spec.2 P.hRun.selection.P
    (packet8AtomicDensityStoppedScaleCap_spec hScale).1
  obtain ⟨C, d, hd, hκ, hGram, hBulk⟩ :=
    packet8Density_selectedSampledBulkBounds_of_linearHistory P.hRun.selection.P hcap hr hM.le hHistory
  refine ⟨C, hκ, hGram, ?_⟩
  filter_upwards [stoppedDensityChartAndCoupling P hQuartic hd] with β₀ hChart
  intro hbase β hβ hb x y hx
  obtain ⟨i, hi, hg⟩ := hChart hbase β hβ hb x y hx
  exact ⟨i, hi, fun j => (hBulk i _ (by simpa using hg) j).2⟩

/-- The selected signed memory is the limit of its finite birth column
and, at birth shell zero, the corresponding initial column. -/
theorem packet8_atomicDensityReferenceMemoryLimit_on_stoppedSelection
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hScale : P.hRun.selection.s.val ≤ (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val) :
    Packet8AtomicEventuallyOn P (fun A J =>
      let D := A.trajectory.native
      let g := J.inverse A.trajectory.quarticLimit
      ∀ ω j t, t ≤ j →
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
        Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t +
          if t = 0 then nativeInitialColumn D g w L j else 0)
          atTop (𝓝 (packet8ReferenceMemory D g ω j t))) := by
  let H := packet8_referenceMemory_tendsto_of_proposition10 P.hRun.support.val
    P.hRun.support.property hPrinted
  obtain ⟨r, hr, hMem⟩ := H.choose_spec.2 P.hRun.selection.P
    (packet8AtomicDensityStoppedScaleCap_spec hScale).2.2.2.2
  filter_upwards [stoppedDensityChartAndCoupling P hQuartic hr] with β₀ hChart
  intro hbase β hβ hb x y hx
  obtain ⟨i, hi, hg⟩ := hChart hbase β hβ hb x y hx
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  change ∀ ω j t, t ≤ j → _
  have h (D : AdaptedInfraredCutoffData) (hD : D = packet7C3SelectedChart P.hRun.selection.P i) :
      ∀ ω j t, t ≤ j →
      let g := J.inverse A.trajectory.quarticLimit
      let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
      Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t +
        if t = 0 then nativeInitialColumn D g w L j else 0)
        atTop (𝓝 (packet8ReferenceMemory D g ω j t)) := by
    rw [hD]
    exact hMem i _ hg
  exact h A.trajectory.native hi

/-- The selected ordinary-history mark bounds the physical minus
reference carry at the stopped inverse coupling. -/
theorem packet8_atomicDensityCarry_on_stoppedSelection
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hScale : P.hRun.selection.s.val ≤ (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val)
    (hFlow : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    (hHistory : Packet8C3OrdinaryHistoryMarkOn P) :
    ∃ B > (0 : ℝ), Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      ∀ j, ‖(T.prescription.normalization j)⁻¹ - nativeCarry T.native j g‖ ≤
        B * d * decay (1 / 8)^j) := by
  obtain ⟨B, hB, hMark⟩ := hHistory
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFlow⟩ := hFlow
  obtain ⟨cut, hPhys⟩ := along_stopped P.hRun hFlow
  obtain ⟨_, _, _, hRef⟩ :=
    packet8_atomicDensitySampledBulkBounds_on_stoppedSelection P hPrinted hQuartic hScale
      (cap := 1) one_pos
  let R := packet8_stoppedReference_of_packet5On P
  have hDisc := packet8_atomicStoppedCoupling_mem_commonDiscs_of_quarticOn P hQuartic
    (Ru := 1) (Rv := R.ρ) (by norm_num) R.radius_pos
  refine ⟨4 * B, by positivity, ?_⟩
  filter_upwards [hMark, hRef, hDisc, eventually_ge_atTop cut] with β₀ hMark hRef hDisc hCut
  intro hbase β hβ hb x y hx T g d j
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  have hg : |g| < R.ρ := by simpa using mem_ball_zero_iff.mp (hDisc hbase β hβ hb x y hx).2
  have hPhysical := (hPhys β₀ hCut β hβ hb x y hx).2.2.2.1 (j + 1)
  have hNormPhysical : 1 / 2 ≤ ‖T.prescription.normalization j‖ := by
    change 1 / 2 ≤ ‖(1 : ℂ) + (T.normalization.z (j + 1) : ℂ)‖
    have h := norm_sub_norm_le (1 : ℂ) (-(T.normalization.z (j + 1) : ℂ))
    simp only [norm_one, norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs] at h
    linarith
  obtain ⟨i, hChart, hBounds⟩ := hRef hbase β hβ hb x y hx
  have hDiv : nativeDivisor T.native g (j + 1) ≠ 0 ∧
      ‖(nativeDivisor T.native g (j + 1))⁻¹‖ ≤ 17 / 16 := by
    change A.trajectory.native = _ at hChart
    change nativeDivisor A.trajectory.native g (j + 1) ≠ 0 ∧
      ‖(nativeDivisor A.trajectory.native g (j + 1))⁻¹‖ ≤ 17 / 16
    rw [hChart]
    exact ⟨(hBounds (j + 1)).1, (hBounds (j + 1)).2.1⟩
  have hNormReference : 1 / 2 ≤ ‖nativeDivisor T.native g (j + 1)‖ := by
    have h := hDiv.2
    rw [norm_inv] at h
    have hpos := norm_pos_iff.mpr hDiv.1
    have hMul := (inv_le_iff_one_le_mul₀ hpos).1 h
    linarith
  have hBound := hMark hbase β hβ hb x y hx j
  have hCarry := packet8_densityCarry_sub_le_of_fieldMark T J.inverse R.radius_pos J.field_pos hg
    (J.field_real g hg) j hNormPhysical hNormReference
    (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hBound)
  refine hCarry.trans_eq ?_
  unfold decay
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show -(1 / 8 : ℝ) * (j : ℝ) = -(j : ℝ) / 8 by ring]
  ring

/-- The reference memory cap and the retained calibration reduce the
stopped density supply to multiplier closure and the signed defect. -/
theorem packet8_atomicDensityOn_of_stoppedDensityScaleCap_and_signedDefect
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hCal : P.hRun.selection.InitialDensityCalibration)
    (hScale : P.hRun.selection.s.val ≤ (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val)
    {r : ℝ} {rho : _ → ℤˣ → ℂ → ℂ}
    (hR1 : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P.hRun.selection.P) r rho)
    (hClosed : ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r))
    {K : ℝ} (hDefect : Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      ∀ a ω j, ‖packet8DensityDefect T g a ω j‖ ≤ K * d * decay (1 / 16)^j)) :
    ∃ C > (0 : ℝ), Packet8AtomicDensityOn P C := by
  obtain ⟨Kref, hKref, hRef⟩ := packet8_atomicReferenceDensityEstimatesOn_of_closedMultiplier
    P hPrinted hQuartic (packet8AtomicDensityStoppedScaleCap_spec hScale).2.1 hR1 hClosed
  exact packet8_atomicDensityOn_of_selectedCalibration_and_signedDefect P
    hQuartic hKref hRef hCal hDefect

/-- Supply the atomic density on the choice that retains the terminal,
causal-flow and density scale caps. The two remaining estimates are
evaluated on this same stopped family. -/
theorem packet8_atomicDensitySupply_on_densityCappedSelection_of_closedMultiplier_and_signedDefect
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    let selected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithScaleCap
        hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
        (fun support => packet8AtomicDensityStoppedScaleCap support hPrinted)
    let I (F : Family) (hF : Admissible F) := (selected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (selected F hF).choose_spec.2.2.1
    (∀ F hF, let P := I F hF
      ∃ r rho, Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P.hRun.selection.P) r rho ∧
        ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r)) →
    (∀ F hF, let P := I F hF
      ∃ K : ℝ, Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
        let T := A.trajectory
        let g := J.inverse T.quarticLimit
        let d := P.nativeScale β ⟨(x, y), hx⟩
        ∀ a ω j, ‖packet8DensityDefect T g a ω j‖ ≤ K * d * decay (1 / 16)^j)) →
    Packet8AtomicSupplyOn I hCaps (fun P => ∃ C > (0 : ℝ), Packet8AtomicDensityOn P C) := by
  intro selected I hCaps hClosed hResidual F hF
  dsimp only
  intro _ _
  obtain ⟨_, _, _, _, hQ, _, _, _, _, _, _, _, hCal, _, _, _, hScale⟩ :=
    (selected F hF).choose_spec
  obtain ⟨r, rho, hR1, hClosed⟩ := hClosed F hF
  obtain ⟨K, hResidual⟩ := hResidual F hF
  exact packet8_atomicDensityOn_of_stoppedDensityScaleCap_and_signedDefect
    (I F hF) hPrinted hQ hCal hScale hR1 hClosed hResidual

end TiltedIsing.Impl.RG.Weak51
