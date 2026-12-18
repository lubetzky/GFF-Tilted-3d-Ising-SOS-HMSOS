-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledInputBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledInitial
import TiltedIsing.Impl.Transfer.LastModeMovingF54ReflectedInitial
import TiltedIsing.Impl.Transfer.LastModeMovingSamplingProjection
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import all TiltedIsing.Impl.Transfer.LastModeMovingInitialLog
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # The sampled representative of the compensated ultraviolet seed -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Start the finite sampled recursion from the same compensated interaction
as its planar input. The shift from the untrimmed to the sampled
representative vanishes on the active modes and preserves the incoming
comparison norm exactly. The ultraviolet scalar is carried by the finite
prefix theorem (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledSeedRestart_of_uvReadout
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p)
    (hball : ∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell 0 → momentumNorm q ≤ W.radius)
    (hrad : W.radius ≤ jetEnlargedSamplingRadius D 0)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (θ : AddChar (ℤ × ℤ) ℂ)
    (C : JetFlowConstants) (δ η : ℝ) (J : ℕ)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (X : FiniteVolumeJetChart Γ) (initialLog : Algebra d) :
    let s := infraredScale D.shell 0
    let κ := C.κ / 2
    let hκ := half_pos C.κ_pos
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let A := sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    ∀ hτ : ∀ ν z, ‖τ ν z‖ = 1,
    let phase (a : Fin 4) :=
      (if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹
        else τ (infraredLabelFlavor a) : AddChar (ℤ × ℤ) ℂ).compAddMonoidHom Γ.subtype
    let hphase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (z : Γ) :
        ‖phase (α i.succ).1 z‖ = 1 := by
      dsimp only [phase, AddChar.compAddMonoidHom_apply]
      split_ifs
      · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
      · exact hτ _ _
    letI := jetF54SamplingKernel D
    let G := sourceRGIntegration D g
    let bare := G.flowInput D.shell (criticalOuterHistory A) V 0
    V.localReadout (infraredScale Dh.shell 0) = A.localCoefficients 0 →
    JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (g j))
      D.shell (criticalOuterHistory A) V J η δ →
    ∀ hV : V.FiniteAt κ C.ρ s,
    let raw := V.periodizedChart Γ (fun _ α i => phase (α i.succ).1)
      hphase κ C.ρ s hκ.le hρ hs hV
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := Finset.univ.filter (fun i => adaptedInfraredCutoff D 0 (q i) ≠ 0)
    let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let read := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ s
    WitnessGridChartBalanced X →
    E (NormedSpace.exp initialLog) = E (IsNilpotent.exp (read X)) →
    ∃ hbare : bare.FiniteAt κ C.ρ s,
      let bulk := bare.periodizedChart Γ (fun _ α i => phase (α i.succ).1)
        hphase κ C.ρ s hκ.le hρ hs hbare
      let U₀ := X + (bulk - raw)
      WitnessGridChartBalanced U₀ ∧
        E (NormedSpace.exp initialLog) = E (IsNilpotent.exp (read U₀)) ∧
        ‖U₀ - bulk‖ = ‖X - raw‖ := by
  intro s κ hκ hρ hs Dh R g A τ hτ phase hphase G bare hlocal hflow hV raw q active E read hX hInit
  letI := jetF54SamplingKernel D
  have htrim : (V.trim D.shell 0).FiniteAt κ C.ρ s :=
    ((V.trim D.shell 0).normAt_le_of_spatialWeight_le hs.le (half_le_self C.κ_pos.le)).trans_lt
      ((hflow.1 0 (Nat.zero_le _)).trans_lt ENNReal.ofReal_lt_top)
  have hbare : bare.FiniteAt κ C.ρ s :=
    (JetKernel.localize_finiteAt _ _ _ _ _).add htrim hs.le
  have hraw : (sourceRGRemainder s V).FiniteAt κ C.ρ s :=
    hV.add ((JetKernel.localize_finiteAt _ _ _ _ _).smul (-1)) hs.le
  let W' : RenormalizedQuasiparticleInteraction :=
    { lattice := W.lattice
      balanced := W.balanced
      fermiPoint := D.shell.p
      radius := W.radius
      radius_pos := W.radius_pos
      separated := by simpa only [← hp] using W.separated }
  obtain ⟨hbal, hreadout, herr⟩ :=
    lastMode_sampledInitialChart_of_outerComparison Γ D W' rfl τ hτ grid hball hrad
      hκ hρ hs (JetKernel.LowEquivalent.refl W'.radius V) hV hV hraw htrim G A hlocal.symm X hX hbare
  refine ⟨hbare, ?_⟩
  intro bulk U₀
  have hactive : E (read U₀) = E (read X) :=
    lastMode_cutoffReadout_eq_of_adaptedBallReadout D 0 q _ _ hreadout
  have hnilX := (witnessGridChartPolynomial_even_nilpotent Γ D.shell.p τ grid κ C.ρ s hρ hs X hX).2
  have hnilU := (witnessGridChartPolynomial_even_nilpotent Γ D.shell.p τ grid κ C.ρ s hρ hs U₀ hbal).2
  have hexp (F : Algebra d) : E (NormedSpace.exp F) = NormedSpace.exp (E F) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) E
      E.toLinearMap.continuous_of_finiteDimensional F
      (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top F 0)
  refine ⟨hbal, ?_, herr⟩
  rw [hInit, ← lastMode_exp_eq_nilpotent _ hnilX, ← lastMode_exp_eq_nilpotent _ hnilU, hexp, hexp, hactive]

end TiltedIsing.Impl.Transfer
