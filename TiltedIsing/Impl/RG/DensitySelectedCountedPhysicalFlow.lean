-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedCountedMemory
public import TiltedIsing.Impl.RG.DensityCountedProjectedFlowInputs
public import TiltedIsing.Impl.RG.DensitySelectedInitialEnvelope
import TiltedIsing.Impl.RG.DensitySelectedInitialLocal
import TiltedIsing.Impl.RG.DensitySelectedSingletonRows
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedPhysicalHistory

/-! # Physical flow of the corrected singleton on the counted selection -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Packet3 Transfer Weak51.FiniteWindow.TwoRun
open scoped ENNReal

local notation "X" => SourceRGRawSourceSpace

set_option backward.isDefEq.respectTransparency false in
/-- On the explicit stopped selection, the counted blocks read the
corrected singleton on the same causal run as the primitive unit entries. -/
theorem Packet8CenteredOperatorReserve.physicalFlowAlong_of_countedEnvelope
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support cap κCap : P188.Pos}
    (R : Packet8CenteredOperatorReserve support cap κCap)
    {P : P188.Selection F W support} (hScale : P.s.val ≤ cap.val)
    {C : JetFlowConstants} {B M K cPlanar Cp Cstep : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hK : 0 < K) (hPlanar : 0 < cPlanar) (hCp : 0 < Cp)
    (hGram : 50 * Real.sqrt cPlanar ≤ C.ρ) (hκ : R.κ.val ≤ C.κ / 8)
    (hDegree : R.degreeFloor.val ≤ C.ρ) (hStep : 1 ≤ Cstep)
    (hCaps : P188.Along P fun _ T => T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hOps : P188.Along P fun d T =>
      ∃ (κFlow ρFlow : ℝ) (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow),
        O.initialInteraction = T.compensated ∧ O.FlowIsCausal ∧ T.history = O.flow.history ∧
        O.dBeta = d ∧ O.toProduction.HasCausalNormalization B ∧ B * d ^ 2 ≤ 1 / 32 ∧
        ∀ j, Nonempty (HmsosSampledOneSourceShellOperators T.native O.toProduction
          R.κ.val C.ρ Cstep j))
    (hCut : P188.Along P fun _ T => ∀ j,
      ‖jetAdaptedMomentumInverse T.native‖ * (4 * infraredScale T.native.shell j) < Real.pi)
    (hInit : P.InitialSingletonRemainder R.κ.val C.ρ) (hEnv : P.CorrectedDensityEnvelope C)
    (hRead : R.κ.val ≤ p8YPhysical_memory_eq_unitMatrix_of_projectedOperators_uniform.choose) :
    ∃ Q ≥ 1, P188.Along P fun d T => ∀ r : Fin 3,
      ∃ (κFlow ρFlow : ℝ) (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow)
        (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) X) (state free : ℕ → X),
        O.FlowIsCausal ∧ O.initialInteraction = T.compensated ∧
        T.history = O.flow.history ∧ O.dBeta = d ∧
        CoefficientRgPhysicalSourceFlowInputsAt T.native O.toProduction
          (T.sourceField (E := {(0, r)})) (fun _ => 1) R.κ.val C.ρ B Q (19 / 32) S state free ∧
        CoefficientRgPhysicalSourceReadoutInputs T.native O.normalizedShells O.prescribedHistory
          O.initialInteraction T.sourceField (F := {(0, r)}) (fun _ => 1) ∧
        ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) {j k : ℕ}, k ≤ j →
          ∀ u v, S.memory j k (fun i l => if (i, l) = (a, b) then 1 else 0) u v =
            (packet8NativeRunYPhysical T).toPrimitive.unitMatrix j k e (u, v) (a, b) := by
  have hκC : R.κ.val ≤ C.κ := hκ.trans (by linarith only [C.κ_pos])
  have hMemory := R.projectedMemoryAlong_of_countedOperators hScale hB hM hK hPlanar hCp
    hGram hκC hDegree hStep hCaps hOps hRead
  have hCausal : Packet8SelectedCausalFlowCapsAlong P :=
    ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hCaps⟩
  have hShellsAt := R.shells P hScale hCausal
  obtain ⟨a₀, K₀, radius, hRadius, hEnvelope⟩ := hEnv.singletonEnvelopeAlong R.κ.property.le hκ
  have hCorrected : P188.Along P (fun _ T => P188.Corrected T a₀ ⟨1, one_pos⟩ K₀ radius) := by
    unfold P188.Along at hEnvelope ⊢
    exact hEnvelope.mono fun _ hAt h ξ i sites => (hAt h ξ i sites).1
  obtain ⟨Q₀, hQ₀, hLocal⟩ := P.physicalSourceReadout_zero_uniform_of_corrected hRadius hCorrected
  obtain ⟨Cseed, hCseed, hInit⟩ := hInit
  let Q := max Q₀ (max (2 * Cstep) (max Cseed (Cstep * Cseed)))
  have hQ : 1 ≤ Q := hQ₀.trans (le_max_left ..)
  have hQb : 2 * Cstep ≤ Q := (le_max_left ..).trans (le_max_right ..)
  have hQs : Cseed ≤ Q := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hQi : Cstep * Cseed ≤ Q := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  let d β := coefficientRgMovingScale P.B.val P.q.val β
  have hSmallRate : Tendsto (fun β => (R.c₁ / R.cΓ) * (M * d β)) atTop (nhds 0) := by
    have hd : Tendsto d atTop (nhds 0) := firstBulkRate_tendsto_zero P.B.val P.q.val P.q.property
    simpa only [mul_zero] using (hd.const_mul M).const_mul (R.c₁ / R.cΓ)
  have hSmallAt := hSmallRate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨Q, hQ, ?_⟩
  unfold P188.Along at hCaps hMemory hShellsAt hEnvelope hLocal hCut hInit ⊢
  filter_upwards [hCaps, hMemory, hShellsAt, hEnvelope, hLocal, hCut, hInit, hSmallAt]
    with β hCaps hMemory hShellsAt hEnvelope hLocal hCut hInit hSmall
  intro hb ξ i sites r
  have hSmallRun : (R.c₁ / R.cΓ) * (M * d β) < 1 / 2 := hSmall
  let T := P188.run P β hb ξ i sites
  obtain ⟨κFlow, ρFlow, O, hEndpoint, hFlow, hHistory, hd, hNorm, hNormSmall, hd₁, hCold,
    op, proj, carry, hProj, hCarry, hProjCoord, hCarryCoord, _, _, hEntry⟩ := hMemory hb ξ i sites
  let O' := O.toProduction
  have hd' : O'.dBeta = d β := hd
  have hFlow' : O'.FlowIsCausal := hFlow
  have hNorm' : B * O'.dBeta ^ 2 ≤ 1 / 32 := hd'.symm ▸ hNormSmall
  have hShell : O.normalizedShells = T.shells := by
    obtain ⟨_, _, _, _, _, hh, _, _, hs, _, _⟩ := hFlow
    unfold Packet8NativeTrajectoryAt.shells Packet8NativeTrajectoryAt.normalization
    rw [hHistory.trans hh]
    exact hs
  have hPres : O.prescribedHistory = T.prescription := by
    obtain ⟨_, _, _, _, _, hh, _, _, _, hp, _⟩ := hFlow
    unfold Packet8NativeTrajectoryAt.prescription Packet8NativeTrajectoryAt.normalization
    rw [hHistory.trans hh]
    exact hp
  have hTie {j : ℕ} : O'.prescribedHistory.normalization j ≠ 0 := by
    change O.prescribedHistory.normalization j ≠ 0
    rw [O.normalization_eq_referenceRatio_of_causal hFlow j]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (O.referenceNormalization_pos (j + 1)).ne')
      (Complex.ofReal_ne_zero.mpr (O.referenceNormalization_pos j).ne')
  have hζ (j : ℕ) : ‖(O'.prescribedHistory.normalization j)⁻¹‖ ≤ 17 / 16 := by
    have h := O'.sourceNormalization_inv_norm_le_of_causal hFlow' hNorm
      (hNorm'.trans (by norm_num)) j
    exact h.trans (by linarith only [hNorm'])
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hGram' : 50 * Real.sqrt R.cΓ ≤ C.ρ := R.gram_degree.trans hDegree
  have hReserve (j : ℕ) : Real.sqrt (‖(O'.prescribedHistory.normalization j)⁻¹‖ / 2) +
      Real.sqrt R.cΓ / C.ρ ≤ 4 / 5 := by
    have hSqrt : Real.sqrt (‖(O'.prescribedHistory.normalization j)⁻¹‖ / 2) ≤ 3 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hζ j]⟩
    have hDiv : Real.sqrt R.cΓ / C.ρ ≤ 1 / 50 :=
      (div_le_iff₀ hρ).mpr (by linarith only [hGram'])
    linarith only [hSqrt, hDiv]
  obtain ⟨_, _, _, hShellRows⟩ := hShellsAt hb ξ i sites
  obtain ⟨_, hScaleRows, _, _, _, _, hOrdinary⟩ := (hCaps hb ξ i sites).2
  let G j := Classical.choice ((hShellRows j).1.1.2)
  have hMd : 0 ≤ M * d β := mul_nonneg hM.le (hd' ▸ O'.dBeta_pos.le)
  have hV j := ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt_le_of_spatialWeight_le
    (ρ := C.ρ) (G j).scale_pos.le hκC).trans (hOrdinary j).2
  have hV' j :
      let V := sourceRGSourceFreeInput T.native O.normalizedShells O.prescribedHistory O.initialInteraction j
      V.FiniteAt R.κ.val C.ρ (infraredScale T.native.shell j) ∧
        (V.normAt R.κ.val C.ρ (infraredScale T.native.shell j)).toReal ≤ M * O'.dBeta := by
    dsimp only
    rw [hShell, hPres, hEndpoint, hd']
    exact ⟨(hV j).trans_lt ENNReal.ofReal_lt_top,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hV j)).trans_eq (ENNReal.toReal_ofReal hMd)⟩
  have hSmall' : (R.c₁ / R.cΓ) * (M * O'.dBeta) ≤ 1 / 2 := hd'.symm ▸ hSmallRun.le
  let E : Finset CoefficientRgEdge := {(0, r)}
  let a : CoefficientRgFiniteSource E := fun _ => 1
  have hLine (t : ℂ) : t • a = fun _ => t := by
    funext i
    simp only [a, Pi.smul_apply, smul_eq_mul, mul_one]
  have hEnv' := hEnvelope hb ξ i sites
  have hRadius' : 0 < (radius : ℝ) := by exact_mod_cast hRadius
  obtain ⟨hδ, hDeriv, hExterior, hRows, hMass⟩ :=
    T.runningSingletonRows_of_initialEnvelope hRadius hEnv'.1 r R.κ.property.le hρ hMd
      (fun j => by rw [← hPres]; exact ⟨hTie, hζ j⟩) hGram' G hV hSmallRun
      ⟨(radius : ℝ) / 4, by positivity, by
        change HmsosSampledSourceValueEnvelope (fun t => T.sourceField (t • a)) _ _
        simp_rw [hLine]
        exact hEnv'.2 r⟩
  rw [← hShell, ← hPres, ← hEndpoint] at hδ hDeriv hExterior hRows hMass
  have hCut' := hCut hb ξ i sites
  have hShell' j : SourceRGShellBounds T.native j R.κ.val R.c₁ R.cΓ (O.normalizedShells j) :=
    hShell.symm ▸ (hShellRows j).1
  have hDegree' : 16 * Real.sqrt R.cΓ ≤ C.ρ := by linarith only [hGram', Real.sqrt_nonneg R.cΓ]
  obtain ⟨A, hL, hA, hS, hT⟩ := HmsosSampledOneSourceShellOperators.projectedAt_of_centeredRows
    (T.sourceField (E := E)) a op proj hProj hProjCoord hFlow' hNorm hNorm'
    R.κ.property hρ hDegree' hSmall' hM.le hδ hDeriv hShell' hScaleRows hCut' hReserve hV'
    hExterior (fun j k α => hRows j (2 * k + 2) α) hMass
  have hInit' := hInit hb ξ i sites r
  rw [← hShell, ← hPres, ← hEndpoint] at hInit'
  let U₀ := sourceRGRawOneSource (sourceRGSourceFieldDifference T.native O.normalizedShells
    O.prescribedHistory O.initialInteraction (T.sourceField (E := E)) 0) a
  have hSeedAt : Nonempty (HmsosSampledOneSourceInitialAt T.native R.κ.val C.ρ Cseed (d β) U₀) :=
    hInit'
  obtain ⟨init⟩ := (congrArg (fun q =>
    Nonempty (HmsosSampledOneSourceInitialAt T.native R.κ.val C.ρ Cseed q U₀)) hd'.symm).mp hSeedAt
  obtain ⟨state, hState, hSolve, hReadout⟩ :=
    HmsosSampledOneSourceShellOperators.projectedFlow_solves_of_centeredProjection
      (T.sourceField (E := E)) a op proj carry hCarryCoord A hL hA hS hT R.κ.property.le hρ
      (fun _ => hTie) hδ hDeriv (fun j k α => hRows j (2 * k + 2) α) (hExterior 0) init
  obtain ⟨free, hFlowInputs⟩ :=
    HmsosSampledOneSourceShellOperators.physicalFlowInputs_of_centeredEvolution
      (T.sourceField (E := E)) a op hProj hCarry hCarryCoord hFlow' hNorm hNorm' R.κ.property.le hρ
      (hd'.symm ▸ hd₁) (hd'.symm ▸ hCold) hQ hQb hQs hQi
      ((hLocal hb ξ i sites O' r).trans (le_max_left ..))
      init state (fun j k α => hRows j (2 * k + 2) α) hState hSolve
  exact ⟨κFlow, ρFlow, O, HmsosSampledOneSourceShellOperators.projectedFlow op proj carry,
    fun j => (state j).state, free, hFlow, hEndpoint, hHistory, hd, hFlowInputs, hReadout, hEntry⟩

end TiltedIsing.Impl.RG.Weak51
