-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54Outgoing
public import TiltedIsing.Impl.Transfer.LastModeMovingF54CausalShift
import Mathlib.Tactic

/-! # Winding and active readout for the same causal shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The winding defect and the active-grid replacement use the same
normalized output of the bounded flow. The replacement is the next
canonical input minus the physical absorption term. This supplies both
shell premises of the stopped winding comparison from a single chart
choice (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54CausalOutgoing_of_outputReadout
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
      ∀ k : ℕ,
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
      let s := infraredScale D.shell k
      let t := infraredScale D.shell (k + 1)
      Z = N.Z → g = causal → A = criticalOuterHistory P →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) Hflow →
      V.PhysicalReal → SourceCriticalHistoryReal Hflow →
      B ≤ (T.scale : ℝ) * s →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let κ := C.κ / 2
      let hκ := half_pos C.κ_pos
      let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      let ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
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
      let U := G.flowInput D.shell A V k
      let next := G.flowOutput D.shell A V k
      let I := G.irrelevantFlow D.shell A V (k + 1)
      JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (g j))
        D.shell A V k ε δ →
      U.normAt C.κ C.ρ s ≤ ENNReal.ofReal R → (C.c₁ / C.cΓ) * R ≤ 1 →
      (coefficientRgSampledIntegratedKernel D causal (criticalOuterHistory P) V (k + 1)).localReadout (infraredScale Dh.shell (k + 1)) =
        next.localReadout (infraredScale Dh.shell (k + 1)) →
      ∃ (hU : U.FiniteAt κ C.ρ s) (hnext : next.FiniteAt κ C.ρ t)
        (hinput : (G.flowInput D.shell A V (k + 1)).FiniteAt κ C.ρ t),
        let incoming := U.periodizedChart Γ phase hphase κ C.ρ s hκ.le hρ hs hU
        let raw := next.periodizedChart Γ phase hphase κ C.ρ t hκ.le hρ ht hnext
        let correction := witnessGridChartAlternating Γ τ hτ κ C.ρ t hρ ht
          (lastMode_causalLinearCorrectionChart Γ τ D.shell κ C.ρ t
            (M.torusHistory.z (k + 1) / (1 + M.torusHistory.z (k + 1))))
        let sampled := (G.flowInput D.shell A V (k + 1)).periodizedChart
          Γ phase hphase κ C.ρ t hκ.le hρ ht hinput - correction
        let shift := sampled - raw
        let active := finiteVolumeAdaptedActiveModes D (k + 1)
          (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
        let o := ∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g k) κ C.ρ s C.cΓ hρ hs
          (A.normalization k) incoming r
        ‖witnessGridChartAlternating Γ τ hτ κ C.ρ t hρ ht o - raw‖ ≤
          K * R * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * t)) ∧
        WitnessGridChartBalanced shift ∧
        ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
          (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ t shift) = 0 := by
  obtain ⟨K, rate, hK, hrate, hout⟩ := lastMode_f54Outgoing_of_matchedInput F H B hH hB C hcalc
  refine ⟨K, rate, hK, hrate, ?_⟩
  intro a β δ w Dk M hP hcut hbudget T hshape hlarge θ hθ k D Z Dh Hflow full reference V N P
    causal g A s t hZ hg hA hstep hV hHflow hstop Γ τ κ hκ hs ht hρ χ phase hτ hphase d grid W
    ε R hR G U next I hflow hU hsmall hreadout
  letI := jetF54SamplingKernel D
  have htied := M.f54Shells_eq_of_causalReadouts hZ hg hA
  obtain ⟨hU', hnext, hI, herror, _⟩ := hout a M hP hcut hbudget T hshape hlarge θ hθ k
    htied.1 (htied.2 k) hstop hτ hphase grid W ε R hR hflow hU hsmall
  let L := JetKernel.localize D.shell.p t (A.localCoefficients (k + 1))
  have hL : L.FiniteAt κ C.ρ t := JetKernel.localize_finiteAt _ _ _ _ _
  have hinput : (G.flowInput D.shell A V (k + 1)).FiniteAt κ C.ρ t := hL.add hI ht.le
  refine ⟨hU', hnext, hinput, herror, ?_⟩
  have hcg : g = causal := hg
  have hcA : A = criticalOuterHistory P := hA
  have heq (z : SourceRGNormalizedShells) (Q : JetKernelPrescribedHistory)
      (hz : z = causal) (hQ : Q = criticalOuterHistory P) :
      letI := jetF54SamplingKernel D
      let F := sourceRGIntegration D z
      let U := F.flowOutput D.shell Q V k
      let I := F.irrelevantFlow D.shell Q V (k + 1)
      let input := F.flowInput D.shell Q V (k + 1)
      (coefficientRgSampledIntegratedKernel D causal (criticalOuterHistory P) V (k + 1)).localReadout (infraredScale Dh.shell (k + 1)) =
        U.localReadout (infraredScale Dh.shell (k + 1)) →
      ∀ (hu : U.FiniteAt κ C.ρ t) (hi : I.FiniteAt κ C.ρ t) (hv : input.FiniteAt κ C.ρ t),
        let shift := input.periodizedChart Γ phase hphase κ C.ρ t hκ.le hρ ht hv -
          witnessGridChartAlternating Γ τ hτ κ C.ρ t hρ ht
            (lastMode_causalLinearCorrectionChart Γ τ D.shell κ C.ρ t
              (M.torusHistory.z (k + 1) / (1 + M.torusHistory.z (k + 1)))) -
          U.periodizedChart Γ phase hphase κ C.ρ t hκ.le hρ ht hu
        let active := finiteVolumeAdaptedActiveModes D (k + 1)
          (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
        WitnessGridChartBalanced shift ∧
          ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
            (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ t shift) = 0 := by
    subst z
    subst Q
    intro F₀ U₀ I₀ input₀ hreadout₀ hu hi hv
    exact M.f54CausalShift_of_outputReadout k Γ W τ hτ grid κ C.ρ hκ hρ
      hstep hZ hV hHflow hreadout₀ hu hi hv hphase
  exact heq g A hcg hcA hreadout hnext hI hinput

end TiltedIsing.Impl.Transfer
