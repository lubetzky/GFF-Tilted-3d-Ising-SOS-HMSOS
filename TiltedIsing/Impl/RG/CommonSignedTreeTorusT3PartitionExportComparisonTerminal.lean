-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonDisc
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportTrialScale
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalShellGram

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

local instance comparisonTerminalFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The stopping floor on the comparison frame also holds at each preceding
regular shell and at the selected member's first infrared scale. -/
theorem S8SelectorPoint.shellFloors_of_terminalGeometry
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {N : ℕ} (p : S8SelectorPoint S N β) {lo hi : ℝ}
    (selected : Fin 2 → Fin p.G.modes) :
    let A := movingNativeChart (S.P.O p.i p.y)
    let D := physicalNativeShellChart A
    ∀ (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    PhysicalT3TerminalGeometry p.G A u selected p.frame.J lo hi →
    (∀ j ≤ p.frame.J, lo ≤ (p.T.scale : ℝ) * infraredScale D.shell j) ∧
      lo ≤ (p.T.scale : ℝ) * (S.s.val / 2) := by
  intro A D u hGeo
  have hFloor (j : ℕ) (hj : j ≤ p.frame.J) :
      lo ≤ (p.T.scale : ℝ) * infraredScale D.shell j := by
    apply hGeo.2.1.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold infraredScale
    exact div_le_div_of_nonneg_left D.shell.dStar.property.le (pow_pos zero_lt_two j)
      (pow_le_pow_right₀ one_le_two hj)
  refine ⟨hFloor, ?_⟩
  rw [← uvPlaneExit_infraredScale_zero_member S.P p.i p.y]
  exact hFloor 0 (Nat.zero_le _)

/-- Use the selected curvature ceiling and balance of the prepared prefix
to build the terminal chart on the comparison grid. -/
theorem s8Stopped_comparisonTerminal_of_supportScale_and_balancedPrefix
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    (hs : S.s.val ≤ (s8StoppedScalarSupportScale S.support).val)
    {β : ℝ} {N : ℕ} (p : S8SelectorPoint S N β)
    (selected : Fin 2 → Fin p.G.modes) {E : Finset CoefficientRgEdge} (rUV : ℝ)
    (Q : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T))
    {lo κ ρ r M Berr c : ℝ} :
    let O := S.P.O p.i p.y
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let G := p.G
    let J := p.frame.J
    let Γ := torusFirstStepModePeriodLattice p.T
    let s := infraredScale D.shell
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT G p.frame O
      (S.P.cut p.i) rUV G.sites E
    ∀ (V : JetKernel A.shell.p) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    PhysicalT3ReferenceHistory A V u → (∀ j, ‖KernelChart.z (u j).1‖ ≤ 1 / 4) →
    let project j := ExteriorAlgebra.map (G.projection D j)
    let prep X j := physicalT3NativeRegularPrepared G A u (UV X) j
    let aug X j := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j)
    let ψ (l : JetLeg) x := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
      (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 x
    PhysicalT3TerminalGeometry G A u selected J lo (2 * lo) →
    (∀ j ≤ J, WitnessGridChartBalanced (Q j) ∧ project j (prep 0 j) = project j (G.read D κ ρ j (Q j))) →
    s 0 ≤ 1 →
    (∀ X, ‖X‖ ≤ r → GrassmannEven (UV X) ∧
      ∃ P chart : ℕ → SourcedJetChart Γ, ∀ j ≤ J,
        ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M ∧ aug X j ≠ 0 ∧
        stoppedS8ChartSupport Γ (stoppedSourceSites p.T E) κ ρ (s j) (chart j) ∧
        project j (prep X j - prep 0 j) =
          project j (sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ ρ (s j)
            (2 * G.modes) ψ (chart j)) ∧
        ‖chart j - P j‖ ≤ (7 / 3 : ℝ) ^ j *
          (Berr * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s j)))) →
    S8StoppedTerminalChartAt G A u J selected UV (Q J) lo κ ρ r M Berr c ∧
    ∀ X, ‖X‖ ≤ r → GrassmannEven (UV X) ∧ ∀ j ≤ J, aug X j ≠ 0 := by
  intro O A D G J Γ s UV V u hHistory hz project prep aug ψ hGeo hOrd hScale hPrefix
  have hJ : 0 < p.frame.J := lt_of_lt_of_le (by decide : 0 < 2) hGeo.1
  have hCurv := s8Stopped_terminalCurvature_of_supportScale hs p V u hHistory hz hJ
  exact s8Stopped_terminalChart_of_balancedPrefix G A u UV J selected Q hGeo
    (fun i _ hi => hCurv i hi) hOrd hScale hPrefix

end TiltedIsing.Impl.RG.Packet3

end
