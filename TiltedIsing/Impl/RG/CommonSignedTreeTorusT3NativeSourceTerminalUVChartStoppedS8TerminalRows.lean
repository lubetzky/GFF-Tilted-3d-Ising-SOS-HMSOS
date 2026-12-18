-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8Prefix
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalStoppedRows

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalStoppedMass

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The balanced prefix at the selected stop supplies the D2 prepared rows.
The row bound uses the planar chart mass and the same prefix error. -/
theorem s8Stopped_terminalPreparedRows_of_balancedPrefix
    (b' : ℕ) (κ ρ M B rate : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hRate : 0 ≤ rate) :
    ∃ C ≥ (0 : ℝ), ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
      (J : ℕ) (r : ℝ),
    let D := physicalNativeShellChart A
    let Γ := torusFirstStepModePeriodLattice T
    let s := infraredScale D.shell J
    let ψ l x := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
      (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 x
    let regular := ExteriorAlgebra.map (G.projection D J)
    infraredScale D.shell 0 ≤ 1 →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
      ∃ (v plane : SourcedJetChart Γ),
      ‖plane‖ ≤ (7 / 3 : ℝ) ^ J * M ∧
      ‖v - plane‖ ≤ (7 / 3 : ℝ) ^ J * (B * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s))) ∧
      stoppedS8ChartSupport Γ (stoppedSourceSites T E) κ ρ s v ∧
      regular (physicalT3NativeRegularPrepared G A u (UV X) J -
        physicalT3NativeRegularPrepared G A u (UV 0) J) =
        regular (sourcedJetChartPolynomial Γ (stoppedSourceSites T E) κ ρ s
          (2 * G.modes) ψ v)) →
    PhysicalT3NativeTerminalPreparedRows G A u UV J b' r C := by
  obtain ⟨C, hC, hRows⟩ :=
    physicalT3_nativeTerminalPreparedRows_of_stoppedChart b' κ ρ (M + B) hκ hρ (add_nonneg hM hB)
  refine ⟨C, hC, ?_⟩
  intro T G A u E UV J r D Γ s ψ regular hs hPrefix
  apply hRows G A u UV J r
  intro X hX
  obtain ⟨v, plane, hPlane, hError, hSupport, hRead⟩ := hPrefix X hX
  exact ⟨_, stoppedSourceSites T E, v,
    sourcedTerminal_norm_le_of_stoppedChart D.shell J hs v plane hM hB hRate hPlane hError,
    hSupport.1, hSupport.2, hRead⟩

end TiltedIsing.Impl.RG.Packet3

end
