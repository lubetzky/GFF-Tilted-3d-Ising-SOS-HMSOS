-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledRestart
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellWinding
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Sampled winding charts through a prescribed stopping index -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The periodized inputs and outgoing charts of a sampled matched history
give both the finite-size winding estimate and the active-field replacement
through the prescribed stop. The reference ratios come from the same
sampled history as the counterterm (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledPrefixCharts_of_forwardStep
    (H B Imax : ℝ) (hH : 0 < H) (hB : 0 < B) (hImax : 1 ≤ Imax)
    (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ K rate : ℝ, 0 < K ∧ 0 < rate ∧
      ∀ (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
        (Hflow : SourceCriticalHistory) (δ : ℝ),
      let Dh := criticalHalfCutoff D
      let N := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
      let ζ j := 1 + (N.z (j + 1) : ℂ)
      let P := sourceCriticalPrescribedHistory Hflow ζ
      let g := criticalCausalShells Dh
        (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) N.z N.Z false
      let A := criticalOuterHistory P
      let s := infraredScale D.shell
      ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
      LastModeSampledF54ShellBudget D g ζ H B C →
      (letI := jetF54SamplingKernel D
       let output j := ((sourceRGIntegration D g).flowOutput D.shell A V j).localReadout (infraredScale Dh.shell (j + 1))
       SourceCriticalForwardStep (fun _ j =>
         ⟨fun w => (output j).nu w - 2 * (P.localCoefficients j).nu w,
           fun w i => (output j).slope w i - (P.localCoefficients j).slope w i -
             (N.z (j + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) /
               P.normalization j,
           (output j).quartic - (P.localCoefficients j).quartic⟩) Hflow) →
      V.PhysicalReal → SourceCriticalHistoryReal Hflow →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
      ∀ J : ℕ,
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
      let correction : ℕ → FiniteVolumeJetChart Γ
        | 0 => 0
        | j + 1 => witnessGridChartAlternating Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1))
            (lastMode_causalLinearCorrectionChart Γ τ D.shell κ C.ρ (s (j + 1))
              ((N.z (j + 1) : ℂ) / ζ j))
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
          (∃ hf : (output j).FiniteAt κ C.ρ (s (j + 1)),
            rawBulk j = (output j).periodizedChart Γ phase hphase κ C.ρ (s (j + 1))
              hκ.le hρ (hs (j + 1)) hf) ∧
          ‖witnessGridChartAlternating Γ τ hτ κ C.ρ (s (j + 1)) hρ (hs (j + 1)) o -
            rawBulk j‖ ≤ K * R * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s (j + 1))) ∧
          WitnessGridChartBalanced shift ∧
          ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
            (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s (j + 1)) shift) = 0 := by
  classical
  obtain ⟨K, rate, hK, hrate, hout⟩ :=
    lastMode_sampledF54Shell_winding_of_inputBound H B Imax hH hB hImax C hcalc
  refine ⟨K, rate, hK, hrate, ?_⟩
  intro D V Hflow δ Dh N ζ P g A s hInv hbudget hstep hV hHflow T hshape hlarge θ hθ J
    hstop Γ τ κ hκ hs hρ χ phase hτ hphase d grid W ε R hR G input output hflow hnorm hsmall correction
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
    rw [dite_eq_left hj, sub_add_cancel]
  have hstepOut (j : ℕ) (hj : j < J) := hout D g ζ hInv hbudget T hshape hlarge θ hθ j
    (hsc j hj.le) hτ hphase (input j) R hR (hnorm j hj.le) hsmall
  have houtFin (j : ℕ) (hj : j < J) : (output j).FiniteAt κ C.ρ (s (j + 1)) := by
    rw [show s (j + 1) = s j / 2 from infraredScale_succ D.shell j]
    exact Classical.choose (Classical.choose_spec (hstepOut j hj))
  let rawBulk (j : ℕ) : FiniteVolumeJetChart Γ :=
    if hj : j < J then
      (output j).periodizedChart Γ phase hphase κ C.ρ (s (j + 1)) hκ.le hρ (hs (j + 1))
        (houtFin j hj)
    else 0
  refine ⟨fin, sampled, rawBulk, hsample, ?_⟩
  intro j hj shift active o
  have hraw : rawBulk j = (output j).periodizedChart Γ phase hphase κ C.ρ (s (j + 1))
      hκ.le hρ (hs (j + 1)) (houtFin j hj) := by
    dsimp only [rawBulk]
    rw [dite_eq_left hj]
  refine ⟨⟨houtFin j hj, hraw⟩, ?_, ?_⟩
  · dsimp only [o]
    rw [hsample j hj.le, hraw]
    have he := (Classical.choose_spec (Classical.choose_spec (hstepOut j hj))) grid
    have hwind (u : ℝ) (hu : u = s j / 2) (hOut : (output j).FiniteAt κ C.ρ u) :
        ‖witnessGridChartAlternating Γ τ hτ κ C.ρ u hρ (hu ▸ half_pos (hs j))
          (∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) C.cΓ hρ (hs j)
            (ζ j) ((input j).periodizedChart Γ phase hphase κ C.ρ (s j) hκ.le hρ
              (hs j) (fin j hj.le)) r) -
          (output j).periodizedChart Γ phase hphase κ C.ρ u hκ.le hρ
            (hu ▸ half_pos (hs j)) hOut‖ ≤ K * R * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * u)) := by
      subst u
      exact he
    exact hwind (s (j + 1)) (infraredScale_succ D.shell j) (houtFin j hj)
  · dsimp only [shift, sampled]
    rw [dite_eq_left (show j + 1 ≤ J from hj), hraw]
    have hIFull : (G.irrelevantFlow D.shell A V (j + 1)).FiniteAt C.κ C.ρ (s (j + 1)) :=
      (hflow.1 (j + 1) (Nat.succ_le_succ hj.le)).trans_lt ENNReal.ofReal_lt_top
    have hI : (G.irrelevantFlow D.shell A V (j + 1)).FiniteAt κ C.ρ (s (j + 1)) :=
      ((JetKernel.normAt_le_of_spatialWeight_le _ (hs (j + 1)).le
        (half_le_self C.κ_pos.le)).trans_lt hIFull)
    exact (lastMode_sampledRestart_of_forwardStep D V Hflow hHflow hV j Γ W τ hτ grid κ C.ρ
      hκ hρ hstep (houtFin j hj) hI (fin (j + 1) hj) hphase).2

end TiltedIsing.Impl.Transfer
