-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportBalancedTerminal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalVacuum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- Smallness of the ordinary terminal chart controls the absolute vacuum
orders of the same stopped polynomial used by the sourced comparison. -/
theorem s8Stopped_terminalVacuumMass_of_balancedTerminalChart
    {H lo I : ℝ} (hH : 0 < H) (hlo : 0 < lo) (hI : 0 < I) :
    ∃ Cchart η C : ℝ, 0 ≤ Cchart ∧ 0 < η ∧ 0 ≤ C ∧
    ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
      (J : ℕ) (selected : Fin 2 → Fin G.modes)
      (Q : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
      {κ ρ r M Berr c : ℝ},
    0 ≤ κ → 2 ≤ ρ → rgTorusShapeNorm T ≤ H →
    ‖A.A.symm.toContinuousLinearMap‖ ≤ I → ‖KernelChart.z (u J).1‖ ≤ 1 / 4 →
    S8StoppedTerminalChartAt G A u J selected UV Q lo κ ρ r M Berr c →
    Cchart * ‖Q‖ ≤ η →
    Summable (fun k => ‖physicalT3NativeTerminalVacuumOrder G A u J selected (UV 0) k‖) ∧
    (∑' k, ‖physicalT3NativeTerminalVacuumOrder G A u J selected (UV 0) k‖) ≤ C * ‖Q‖ := by
  let Gcap := (10 * H) / (I⁻¹ * Real.pi)
  have hGcap : 0 ≤ Gcap := by dsimp [Gcap]; positivity
  obtain ⟨b, Cchart, hCchart, hGuards⟩ :=
    s8Stopped_terminalGuards_of_geometry_and_regularChart hH hlo hI
  obtain ⟨η, C, hη, hC, hVacuum⟩ :=
    physicalT3_nativeTerminalVacuum_mass_le_of_prepared b Gcap hGcap
  refine ⟨Cchart, η, C * Cchart, hCchart, hη, mul_nonneg hC.le hCchart, ?_⟩
  intro T G A u E UV J selected Q κ ρ r M Berr c hκ hρ hShape hInv hz hChart hSmall
  obtain ⟨hGeo, hCurv, hBalanced, hOrd, _, _⟩ := hChart
  obtain ⟨m, act, hm, _, hSupport, _, hCov, hPrepared⟩ :=
    hGuards G A u (UV 0) J selected κ ρ hκ hρ Q hGeo hShape hInv hz hCurv hBalanced hOrd
  obtain ⟨hSum, hMass⟩ :=
    hVacuum m hm G A u J selected (UV 0) act hSupport hCov (hPrepared.trans hSmall)
  exact ⟨hSum, hMass.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hPrepared hC.le)⟩

end TiltedIsing.Impl.RG.Packet3

end
