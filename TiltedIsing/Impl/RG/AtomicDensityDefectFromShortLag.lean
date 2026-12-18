-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityDefectFromPathOn
public import TiltedIsing.Impl.RG.DensitySelectedLongLag
public import TiltedIsing.Impl.RG.DensityPhysicalGrowth
import all TiltedIsing.Impl.RG.AtomicDensityStoppedAssembly
import TiltedIsing.Impl.RG.AtomicDensityCouplingOn
import TiltedIsing.Impl.RG.DensityPhysicalSignedColumns

/-! # Stopped density defect from the physical blocks and short-lag units -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Finset Lozenge
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Reference.GMT17Printed
open scoped Topology

/-- The stopped physical source blocks, their exact source readout, and
the signed comparison of their short-lag entries with the pure birth column. -/
@[expose] def Packet8AtomicPhysicalShortLagOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (K C θ E : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
    let T := A.trajectory
    let g := J.inverse T.quarticLimit
    let d := P.nativeScale β ⟨(x, y), hx⟩
    ∀ r : Fin 3, ∃ (κFlow ρFlow κ ρ : ℝ)
      (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow)
      (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace)
      (state free : ℕ → SourceRGRawSourceSpace),
      O.FlowIsCausal ∧ O.initialInteraction = T.compensated ∧
      T.history = O.flow.history ∧ O.dBeta ≤ d ∧
      CoefficientRgPhysicalSourceFlowInputsAt T.native O.toProduction
        (T.sourceField (E := {(0, r)})) (fun _ => 1) κ ρ K C θ S state free ∧
      CoefficientRgPhysicalSourceReadoutInputs T.native O.normalizedShells O.prescribedHistory
        O.initialInteraction T.sourceField (F := {(0, r)}) (fun _ => 1) ∧
      ∀ j t, t ≤ j → 4 * (j - t) < j → ∀ (ω : Fin 2) (b : Fin 2 × Fin 2),
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor T.native ω)
        let unit (u v : Fin 2) : ℂ := if (u, v) = b then 1 else 0
        let path := ∑ l ∈ range (j+1), decay (1 / 4)^(j-l) * decay (1 / 8)^l
        ∀ᶠ L : ℝ in atTop,
          ‖S.memory j t unit ω ω -
            (if b = (ω, ω) then nativeBirthColumn T.native g w L j t else 0)‖ ≤
            E * d * path * decay (1 / 4)^(j-t))

private theorem physicalReadout_eq_of_causalHistory
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (r : Fin 3)
    {κFlow ρFlow : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow)
    (hCausal : O.FlowIsCausal) (hEndpoint : O.initialInteraction = T.compensated)
    (hHistory : T.history = O.flow.history)
    (hRead : CoefficientRgPhysicalSourceReadoutInputs T.native O.normalizedShells O.prescribedHistory
      O.initialInteraction T.sourceField (F := {(0, r)}) (fun _ => 1)) :
    O.normalizedShells = T.shells ∧ O.prescribedHistory = T.prescription ∧
    CoefficientRgPhysicalSourceReadoutInputs T.native T.shells T.prescription
      T.compensated T.sourceField (F := {(0, r)}) (fun _ => 1) ∧
    coefficientRgPhysicalSourceReadout T.native O.toProduction (T.sourceField (E := {(0, r)}))
      (fun _ => 1) = fun j => sourceRGRawBilinearReadout (sourceRGRawOneSource
        (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField j)
        (F := {(0, r)}) (fun _ => 1)) := by
  obtain ⟨_, _, _, _, _, hHist, _, _, hShell, hPrescription, _⟩ := hCausal
  have hSame := hHistory.trans hHist
  have hShells : O.normalizedShells = T.shells := by
    unfold Packet8NativeTrajectoryAt.shells Packet8NativeTrajectoryAt.normalization
    rw [hSame]
    exact hShell
  have hPres : O.prescribedHistory = T.prescription := by
    unfold Packet8NativeTrajectoryAt.prescription Packet8NativeTrajectoryAt.normalization
    rw [hSame]
    exact hPrescription
  refine ⟨hShells, hPres, ?_, ?_⟩
  · rwa [hShells, hPres, hEndpoint] at hRead
  · unfold coefficientRgPhysicalSourceReadout
    change (fun j u v => sourceRGRawBilinearReadout (sourceRGRawOneSource
      (sourceRGSourceFieldDifference T.native O.normalizedShells O.prescribedHistory
        O.initialInteraction T.sourceField j) (F := {(0, r)}) (fun _ => 1)) u v) = _
    rw [hShells, hPres, hEndpoint]

private theorem markedPath_of_selectedShortLag
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : P188.Pos}
    (P : VacuumPacketOneMember W support.val s b)
    (hCap : s.val ≤
      (packet8_markedContraction_le_of_shortLagComparison.{0} support.val support.property hPrinted).choose) :
    ∃ R > (0 : ℝ), ∃ Long > (0 : ℝ), ∃ Initial > (0 : ℝ),
      ∀ i (g : ℝ), |g| < R →
      ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X],
      ∀ (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) X)
        (Γ : ℕ → Fin 2 → Fin 2 → ℂ) (state₀ : X) (j : ℕ) (ω : Fin 2)
        (B C G E d : ℝ), 0 ≤ B → 1 ≤ C → 0 ≤ G → 0 ≤ d →
        let D := packet7C3SelectedChart P i
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
        let unit (b : Fin 2 × Fin 2) (u v : Fin 2) : ℂ := if (u, v) = b then 1 else 0
        let path := ∑ l ∈ range (j+1), decay (1 / 4)^(j-l) * decay (1 / 8)^l
        ‖S.forcing state₀ j ω ω‖ ≤ B * d * decay (3 / 4)^j →
        ‖Γ 0 ω ω‖ ≤ C → |g| ≤ G * d →
        (∀ n t, t ≤ n → ‖S.memory n t‖ ≤ B * d * decay (3 / 4)^(n-t)) →
        (∀ t ≤ j, 4 * (j-t) < j → ∀ b : Fin 2 × Fin 2, ∀ᶠ L : ℝ in atTop,
          ‖S.memory j t (unit b) ω ω -
            (if b = (ω, ω) then nativeBirthColumn D g w L j t else 0)‖ ≤
            E * d * path * decay (1 / 4)^(j-t)) →
        let Bpath := max (B + Initial * G * C) (max E (B + Long * G))
        ‖S.forcing state₀ j ω ω +
          (∑ t ∈ range (j+1), ∑ b : Fin 2 × Fin 2, S.memory j t (unit b) ω ω * Γ t b.1 b.2) -
          ∑ t ∈ range (j+1), packet8ReferenceMemory D g ω j t * Γ t ω ω‖ ≤
          Bpath * d * decay (1 / 4)^j + Bpath * d * path *
            ∑ t ∈ range (j+1), decay (1 / 4)^(j-t) * ∑ b : Fin 2 × Fin 2, ‖Γ t b.1 b.2‖ := by
  obtain ⟨R, hR, Long, hLong, Initial, hInitial, hCompare⟩ :=
    (packet8_markedContraction_le_of_shortLagComparison.{0} support.val support.property
      hPrinted).choose_spec.2 P hCap
  refine ⟨R, hR, Long, hLong, Initial, hInitial, ?_⟩
  intro i g hg X normed space S Γ state₀ j ω B C G E d hB hC hG hd D w unit path hForcing hInit hCoupling
    hMemory hShort Bpath
  have hBound := @hCompare i g hg X normed space S Γ state₀ j ω B C G E B d
    hB (zero_le_one.trans hC) hG hB hd hForcing hInit hCoupling hMemory hShort
  have hFirst : B + Initial * G * C ≤ Bpath := le_max_left ..
  have hSecond : max E (B + Long * G) ≤ Bpath := le_max_right ..
  have hPath : 0 ≤ path :=
    sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg (decay_pos _).le _)
  exact hBound.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFirst hd) (pow_nonneg (decay_pos _).le _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hSecond hd) hPath)
      (sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (decay_pos _).le _)
        (sum_nonneg fun _ _ => norm_nonneg _))))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the finite-column comparison at the selected inverse coupling.
The physical blocks supply the growth and long-lag estimates. Their signed
short-lag comparison uses the pure native birth column on the same chart. -/
theorem packet8_atomicDensityDefect_of_flowInputs_and_shortLag
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hScale : P.hRun.selection.s.val ≤ (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val)
    (hCausalCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    (hHistoryMark : Packet8C3OrdinaryHistoryMarkOn P)
    (hShortScale : P.hRun.selection.s.val ≤
      (packet8_markedContraction_le_of_shortLagComparison.{0} P.hRun.support.val
        P.hRun.support.property hPrinted).choose)
    {K C θ E : ℝ} (hC : 1 ≤ C) (hθ : 0 < θ) (hRate : θ < (2 : ℝ) ^ (-(3 / 4 : ℝ)))
    (hFlow : Packet8AtomicPhysicalShortLagOn P K C θ E) :
    ∃ B : ℝ, Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      ∀ r ω j, ‖packet8DensityDefect T g r ω j‖ ≤ B * d * decay (1 / 16)^j) := by
  obtain ⟨B, hB, δ, hδ, hGrowth⟩ := packet8_densityPhysicalGrowth_of_flowInputs (K := K) hC hθ hRate
  obtain ⟨G, hG, hCoupling⟩ := packet8_atomicDensityCouplingAndQuarticOn_of_quarticOn P hQuartic
  obtain ⟨U, hU, hCarry⟩ := packet8_atomicDensityCarry_on_stoppedSelection P hPrinted hQuartic hScale
    hCausalCaps hHistoryMark
  obtain ⟨R, hR, Long, hLong, Initial, hInitial, hCompare⟩ :=
    markedPath_of_selectedShortLag P.hRun.support hPrinted P.hRun.selection.P hShortScale
  obtain ⟨A, q, hq, hDecay⟩ := P.nativeScale_decay
  have hCold := (firstBulkRate_tendsto_zero A q hq).eventually (gt_mem_nhds hδ)
  obtain ⟨cut, hCut⟩ := eventually_atTop.mp (hDecay.and hCold)
  let Bpath := max (B + Initial * G * C) (max E (B + Long * G))
  refine packet8_atomicDensityDefect_of_stoppedCarry_and_markedPath P
    (B := Bpath) (M := 4 * C) hU (by positivity [zero_le_one.trans hC]) hCarry ?_
  unfold Packet8AtomicPhysicalShortLagOn at hFlow
  filter_upwards [hFlow, hCoupling, stoppedDensityChartAndCoupling P hQuartic hR,
    eventually_ge_atTop cut] with β₀ hFlowAt hGAt hChart hcut
  intro hbase β hβ hb x y hx T d g r
  let src j := sourceRGRawOneSource (sourceRGSourceFieldDifference T.native T.shells T.prescription
    T.compensated T.sourceField j) (F := {(0, r)}) (fun _ => 1)
  let Γ j := sourceRGRawBilinearReadout (src j)
  obtain ⟨κFlow, ρFlow, κ, ρ, O, S, state, free, hCausal, hEndpoint, hHistory, hScaleLe,
    hBlocks, hRead, hShort⟩ := hFlowAt hbase β hβ hb x y hx r
  obtain ⟨i, hi, hg⟩ := hChart hbase β hβ hb x y hx
  have hgBound : |g| ≤ G * d := (hGAt hbase β hβ hb x y hx).1
  obtain ⟨hScaleAt, hColdAt⟩ := hCut β (hcut.trans ((le_max_right ..).trans hβ))
  change O.dBeta ≤ d at hScaleLe
  have hd : 0 ≤ d := O.dBeta_pos.le.trans hScaleLe
  have hScaleBound : B * O.dBeta ≤ B * d := mul_le_mul_of_nonneg_left hScaleLe hB.le
  have hdCold : d ≤ δ := (hScaleAt ⟨(x, y), hx⟩).trans hColdAt.le
  obtain ⟨hMemory, hForcing, hGrowth⟩ :=
    hGrowth T.native O.toProduction (T.sourceField (E := {(0, r)})) (fun _ => 1) hBlocks
      (hScaleLe.trans hdCold)
  change O.initialInteraction = T.compensated at hEndpoint
  obtain ⟨hShells, hPres, hReadT, hΓ⟩ := physicalReadout_eq_of_causalHistory T r O
    hCausal hEndpoint hHistory hRead
  change _ = Γ at hΓ
  have hInit : ‖Γ 0‖ ≤ C := hΓ ▸ hBlocks.initial_readout
  have hSigned := (coefficientRgPhysicalSourceMarkedContraction_eq_of_flowInputs
    T.native O.toProduction (T.sourceField (E := {(0, r)})) (fun _ => 1) hBlocks hRead).1
  refine ⟨hReadT, ?_, ?_⟩
  · intro j
    simpa only [hΓ] using hGrowth j
  as_aux_lemma =>
    intro j ω
    change ‖(T.prescription.normalization j)⁻¹ *
      sourceRGRawBilinearReadout (sourceRGRawMarkedContraction (sourceRGPairing T.native T.shells j)
        (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value (src j)) ω ω -
      (∑ t ∈ range (j+1), packet8ReferenceMemory T.native g ω j t * Γ t ω ω)‖ ≤ _
    have hSignedAt := hSigned j ω ω
    change (O.prescribedHistory.normalization j)⁻¹ *
      sourceRGRawBilinearReadout (sourceRGRawMarkedContraction (sourceRGPairing T.native O.normalizedShells j)
        (sourceRGSourceFreeInput T.native O.normalizedShells O.prescribedHistory O.initialInteraction j).value
        (sourceRGRawOneSource (sourceRGSourceFieldDifference T.native O.normalizedShells
          O.prescribedHistory O.initialInteraction T.sourceField j) (F := {(0, r)}) (fun _ => 1))) ω ω = _
      at hSignedAt
    rw [hΓ, hShells, hPres, hEndpoint] at hSignedAt
    rw [hSignedAt]
    change ‖S.forcing (state 0) j ω ω +
        (∑ t ∈ range (j+1), ∑ b : Fin 2 × Fin 2, S.memory j t
          (fun u v => if (u, v) = b then 1 else 0) ω ω * Γ t b.1 b.2) -
        ∑ t ∈ range (j+1), packet8ReferenceMemory T.native g ω j t * Γ t ω ω‖ ≤ _
    have hForcingω : ‖S.forcing (state 0) j ω ω‖ ≤ B * d * decay (3 / 4)^j := by
      refine ((norm_le_pi_norm _ ω).trans (norm_le_pi_norm _ ω)).trans ((hForcing j).trans ?_)
      exact mul_le_mul_of_nonneg_right hScaleBound (pow_nonneg (decay_pos _).le _)
    have hInitω : ‖Γ 0 ω ω‖ ≤ C :=
      ((norm_le_pi_norm _ ω).trans (norm_le_pi_norm _ ω)).trans hInit
    have hMemory' (n t : ℕ) (ht : t ≤ n) : ‖S.memory n t‖ ≤ B * d * decay (3 / 4)^(n-t) := by
      exact (hMemory n t ht).trans
        (mul_le_mul_of_nonneg_right hScaleBound (pow_nonneg (decay_pos _).le _))
    let D := packet7C3SelectedChart P.hRun.selection.P i
    change T.native = D at hi
    have hShortAt (t : ℕ) (ht : t ≤ j) (hLag : 4 * (j-t) < j) (b : Fin 2 × Fin 2) :
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
        let unit (u v : Fin 2) : ℂ := if (u, v) = b then 1 else 0
        let path := ∑ l ∈ range (j+1), decay (1 / 4)^(j-l) * decay (1 / 8)^l
        ∀ᶠ L : ℝ in atTop,
          ‖S.memory j t unit ω ω -
            (if b = (ω, ω) then nativeBirthColumn D g w L j t else 0)‖ ≤
            E * d * path * decay (1 / 4)^(j-t) := by
      simpa only [← hi] using hShort j t ht hLag ω b
    have hRef := congrArg
      (fun D => ∑ t ∈ range (j+1), packet8ReferenceMemory D g ω j t * Γ t ω ω) hi
    rw [hRef]
    exact hCompare i g hg S Γ (state 0) j ω B C G E d hB.le hC hG.le hd
      hForcingω hInitω hgBound hMemory' hShortAt

end TiltedIsing.Impl.RG.Weak51
