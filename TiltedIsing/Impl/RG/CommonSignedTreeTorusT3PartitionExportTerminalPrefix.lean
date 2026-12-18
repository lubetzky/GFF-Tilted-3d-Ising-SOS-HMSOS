-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportCommonDisc

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51

/-- Restrict the balanced prepared prefix to its terminal shell. The chart
and scalar nonvanishing use the same ultraviolet polynomial and disc. -/
theorem s8Stopped_terminalChart_of_balancedPrefix
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (J : ℕ) (selected : Fin 2 → Fin G.modes)
    (Q : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    {lo κ ρ r M Berr c : ℝ} :
    let D := physicalNativeShellChart A
    let Γ := torusFirstStepModePeriodLattice T
    let s := infraredScale D.shell
    let q := physicalT3NativeMomentum G A
    let Z := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) (J - 1)
    let L i := linearDispersion A.shell (G.grid i).1 (q i)
    let project j := ExteriorAlgebra.map (G.projection D j)
    let prep X j := physicalT3NativeRegularPrepared G A u (UV X) j
    let ψ (l : JetLeg) x := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
      (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 x
    PhysicalT3TerminalGeometry G A u selected J lo (2 * lo) →
    (∀ i, i ∉ Finset.univ.image selected → nativeAdaptedInfraredCutoff A J (q i) ≠ 0 →
      ‖(localDispersion A.shell (G.grid i).1 (q i) - L i) / Z‖ ≤ (1 / 2) * ‖L i‖) →
    (∀ j ≤ J, WitnessGridChartBalanced (Q j) ∧ project j (prep 0 j) = project j (G.read D κ ρ j (Q j))) →
    s 0 ≤ 1 →
    (∀ X, ‖X‖ ≤ r → GrassmannEven (UV X) ∧
      ∃ P chart : ℕ → SourcedJetChart Γ, ∀ j ≤ J,
        ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M ∧
        grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j) ≠ 0 ∧
        stoppedS8ChartSupport Γ (stoppedSourceSites T E) κ ρ (s j) (chart j) ∧
        project j (prep X j - prep 0 j) =
          project j (sourcedJetChartPolynomial Γ (stoppedSourceSites T E) κ ρ (s j)
            (2 * G.modes) ψ (chart j)) ∧
        ‖chart j - P j‖ ≤ (7 / 3 : ℝ) ^ j *
          (Berr * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s j)))) →
    S8StoppedTerminalChartAt G A u J selected UV (Q J) lo κ ρ r M Berr c ∧
    ∀ X, ‖X‖ ≤ r → GrassmannEven (UV X) ∧
      ∀ j ≤ J, grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j) ≠ 0 := by
  intro D Γ s q Z L project prep ψ hGeo hCurv hOrd hScale hPrefix
  obtain ⟨hBalance, hRead⟩ := hOrd J le_rfl
  refine ⟨⟨hGeo, hCurv, hBalance, hRead, hScale, ?_⟩, ?_⟩
  · intro X hX
    obtain ⟨_, P, chart, hRows⟩ := hPrefix X hX
    obtain ⟨hMass, _, hSupport, hProj, hError⟩ := hRows J le_rfl
    exact ⟨chart J, P J, hMass, hError, hSupport, hProj⟩
  · intro X hX
    obtain ⟨hEven, P, chart, hRows⟩ := hPrefix X hX
    exact ⟨hEven, fun j hj => (hRows j hj).2.1⟩

end TiltedIsing.Impl.RG.Packet3

end
