-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54CausalOutgoing
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Matched winding charts through a prescribed stopping index -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Choose the reference charts through the stop as the periodized
canonical inputs with their incoming physical corrections removed.
The normalized canonical output at each preceding scale supplies the
raw winding comparison. Only the jets at scales before the stop
need the planar readout comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54CausalPrefixCharts_of_outputReadouts
    (F : DressedDispersionSourceExactZeroFamily)
    (H B : ℝ) (hH : 0 < H) (hB : 0 < B) (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ K rate : ℝ, 0 < K ∧ 0 < rate ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi → LastModeF54ShellBudgetAt M H B C →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
      ∀ J : ℕ,
      let D := M.infrared
      let Z := M.bulk.referenceNormalization
      let Dh := criticalHalfCutoff D
      let Hflow := M.bulk.flow.history
      let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
      let reference := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
      let V := M.bulk.initialInteraction
      let N := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
      let P := sourceCriticalPrescribedHistory Hflow (fun j => 1 + (N.z (j + 1) : ℂ))
      let causal := criticalCausalShells Dh full N.z N.Z false
      let g := M.bulk.normalizedShells
      let A := M.bulk.prescribedHistory
      let s := infraredScale D.shell
      Z = N.Z → g = causal → A = criticalOuterHistory P →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) Hflow →
      V.PhysicalReal → SourceCriticalHistoryReal Hflow →
      B ≤ (T.scale : ℝ) * s J →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let κ := C.κ / 2
      let hκ := half_pos C.κ_pos
      let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
      let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
      let χ (l : JetLeg) := if l.1.val % 2 = 0 then
        (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
      let phase (n : ℕ) (b : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
        (χ (b j.succ)).compAddMonoidHom Γ.subtype
      ∀ (hτ : ∀ v x, ‖τ v x‖ = 1) (hphase : ∀ n b j γ, ‖phase n b j γ‖ = 1),
      ∀ {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
        (W : RenormalizedQuasiparticleInteraction) (ε R : ℝ), 0 ≤ R →
      letI := jetF54SamplingKernel D
      let G := sourceRGIntegration D g
      let input j := G.flowInput D.shell A V j
      let output j := G.flowOutput D.shell A V j
      JetFlowTheorem1StatementWithSampling C (fun l => sourceRGShellPairing D (g l))
        D.shell A V J ε δ →
      (∀ j ≤ J, (input j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal R) →
      (C.c₁ / C.cΓ) * R ≤ 1 →
      (∀ j < J, (coefficientRgSampledIntegratedKernel D causal (criticalOuterHistory P) V (j + 1)).localReadout (infraredScale Dh.shell (j + 1)) =
        (output j).localReadout (infraredScale Dh.shell (j + 1))) →
      let correction : ℕ → FiniteVolumeJetChart Γ
        | 0 => 0
        | j + 1 => witnessGridChartAlternating Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1))
            (lastMode_causalLinearCorrectionChart Γ τ D.shell κ C.ρ (s (j + 1))
              (M.torusHistory.z (j + 1) / (1 + M.torusHistory.z (j + 1))))
      ∃ (fin : ∀ j ≤ J, (input j).FiniteAt κ C.ρ (s j))
        (sampled rawBulk : ℕ → FiniteVolumeJetChart Γ),
        (∀ j (hj : j ≤ J), sampled j + correction j =
          (input j).periodizedChart Γ phase hphase κ C.ρ (s j) hκ.le hρ (hs j) (fin j hj)) ∧
        ∀ j < J,
          let shift := sampled (j + 1) - rawBulk j
          let active := finiteVolumeAdaptedActiveModes D (j + 1)
            (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
          let o := ∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) C.cΓ hρ (hs j)
            (A.normalization j) (sampled j + correction j) r
          ‖witnessGridChartAlternating Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1)) o -
            rawBulk j‖ ≤ K * R * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s (j + 1))) ∧
          WitnessGridChartBalanced shift ∧
          ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
            (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s (j + 1)) shift) = 0 := by
  classical
  obtain ⟨K, rate, hK, hrate, hout⟩ := lastMode_f54CausalOutgoing_of_outputReadout F H B hH hB C hcalc
  refine ⟨K, rate, hK, hrate, ?_⟩
  intro a β δ w Dk M hP hcut hbudget T hshape hlarge θ hθ J D Z Dh Hflow full reference V N P
    causal g A s hZ hg hA hstep hV hHflow hstop Γ τ κ hκ hs hρ χ phase hτ hphase d grid W
    ε R hR G input output hflow hnorm hsmall hreadouts correction
  letI := jetF54SamplingKernel D
  have hsc (j : ℕ) (hj : j ≤ J) : B ≤ (T.scale : ℝ) * s j := by
    refine hstop.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold s infraredScale
    exact div_le_div_of_nonneg_left D.shell.dStar.property.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)
  have fin (j : ℕ) (hj : j ≤ J) : (input j).FiniteAt κ C.ρ (s j) :=
    (((input j).normAt_le_of_spatialWeight_le (hs j).le (half_le_self C.κ_pos.le)).trans
      (hnorm j hj)).trans_lt ENNReal.ofReal_lt_top
  let sampled (j : ℕ) : FiniteVolumeJetChart Γ :=
    if hj : j ≤ J then
      (input j).periodizedChart Γ phase hphase κ C.ρ (s j) hκ.le hρ (hs j) (fin j hj) - correction j
    else 0
  have hsample (j : ℕ) (hj : j ≤ J) :
      sampled j + correction j =
        (input j).periodizedChart Γ phase hphase κ C.ρ (s j) hκ.le hρ (hs j) (fin j hj) := by
    dsimp only [sampled]
    rw [dif_pos hj, sub_add_cancel]
  have hflowAt (j : ℕ) (hj : j < J) :
      JetFlowTheorem1StatementWithSampling C (fun l => sourceRGShellPairing D (g l))
        D.shell A V j ε δ :=
    ⟨fun l hl => hflow.1 l (hl.trans (Nat.succ_le_succ hj.le)),
      fun l hl => hflow.2 l (hl.trans hj.le)⟩
  have hstepOut (j : ℕ) (hj : j < J) := hout a M hP hcut hbudget T hshape hlarge θ hθ j
    hZ hg hA hstep hV hHflow (hsc j hj.le) hτ hphase grid W ε R hR
    (hflowAt j hj) (hnorm j hj.le) hsmall (hreadouts j hj)
  let rawBulk (j : ℕ) : FiniteVolumeJetChart Γ :=
    if hj : j < J then
      (output j).periodizedChart Γ phase hphase κ C.ρ (s (j + 1)) hκ.le hρ (hs (j + 1))
        (Classical.choose (Classical.choose_spec (hstepOut j hj)))
    else 0
  refine ⟨fin, sampled, rawBulk, hsample, ?_⟩
  intro j hj shift active o
  have hraw : rawBulk j = (output j).periodizedChart Γ phase hphase κ C.ρ (s (j + 1))
      hκ.le hρ (hs (j + 1)) (Classical.choose (Classical.choose_spec (hstepOut j hj))) := by
    dsimp only [rawBulk]
    rw [dif_pos hj]
  have hnext := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstepOut j hj)))
  have hsuc : j + 1 ≤ J := hj
  have hsampleNext : sampled (j + 1) =
      (input (j + 1)).periodizedChart Γ phase hphase κ C.ρ (s (j + 1))
        hκ.le hρ (hs (j + 1)) (fin (j + 1) hsuc) - correction (j + 1) := by
    dsimp only [sampled]
    rw [dif_pos hsuc]
  constructor
  · dsimp only [o]
    rw [hsample j hj.le, hraw]
    exact hnext.1
  · dsimp only [shift]
    rw [hsampleNext, hraw]
    exact hnext.2

end TiltedIsing.Impl.Transfer
