-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalChartMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalUnits

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

/-- On the chosen stop, the active enumeration and the covariance bound
also control the ordinary prepared interaction from its regular chart. -/
theorem s8Stopped_terminalGuards_of_geometry_and_regularChart
    {H lo I : ℝ} (hH : 0 < H) (hlo : 0 < lo) (hI : 0 < I) :
    ∃ b : ℕ, ∃ B ≥ (0 : ℝ),
    ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (UV : Algebra G.modes) (J : ℕ) (selected : Fin 2 → Fin G.modes)
      (κ ρ : ℝ) (_hκ : 0 ≤ κ) (_hρ : 2 ≤ ρ)
      (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
    let q := physicalT3NativeMomentum G A
    let z := KernelChart.z (u J).1
    let Z := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) (J - 1)
    let L i := linearDispersion A.shell (G.grid i).1 (q i)
    let g i := physicalT3TerminalCovariance G A J (u J).1 selected i i
    let project := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) J)
    PhysicalT3TerminalGeometry G A u selected J lo (2 * lo) →
    rgTorusShapeNorm T ≤ H → ‖A.A.symm.toContinuousLinearMap‖ ≤ I → ‖z‖ ≤ 1 / 4 →
    (∀ i, i ∉ Finset.univ.image selected → nativeAdaptedInfraredCutoff A J (q i) ≠ 0 →
      ‖(localDispersion A.shell (G.grid i).1 (q i) - L i) / Z‖ ≤ (1 / 2) * ‖L i‖) →
    WitnessGridChartBalanced U →
    project (physicalT3NativeRegularPrepared G A u UV J) =
      project (G.read (physicalNativeShellChart A) κ ρ J U) →
    ∃ (m : ℕ) (act : Fin (m + 2) ↪ Fin G.modes),
      m ≤ b ∧ act ∘ Fin.natAdd m = selected ∧
      (∀ i, i ∉ Set.range (act ∘ Fin.castAdd 2) → g i = 0) ∧
      (∀ i, nativeAdaptedInfraredCutoff A J (q (act i)) ≠ 0) ∧
      (∀ i, ‖g (act (Fin.castAdd 2 i)) / (T.scale : ℂ)‖ ≤ (10 * H) / (I⁻¹ * Real.pi)) ∧
      ‖physicalT3NativeTerminalPrepared G A u J UV act‖ ≤ B * ‖U‖ := by
  have hhi : 0 ≤ 2 * lo := by positivity
  obtain ⟨b, hCount⟩ := physicalT3_nativeTerminalActive_card_le hH hhi hI.le
  obtain ⟨B, hB, hPrepared⟩ := physicalT3_nativeTerminalPrepared_le_of_chart b H lo (2 * lo) I hlo
  refine ⟨b, B, hB, ?_⟩
  intro T G A u UV J selected κ ρ hκ hρ U q z Z L g project
    hGeo hShape hInv hz hCurv hBalanced hProj
  have hNear := hGeo.2.2.2.1
  have hSelected : Function.Injective selected := by
    intro v w h
    simpa only [hNear.1] using congrArg (fun j => (G.grid j).1) h
  obtain ⟨m, act, hm, hAct, hCovSupport, hSupport⟩ :=
    physicalT3_nativeTerminalActive_embedding G A J (u J).1 selected hSelected
      hGeo.2.2.2.2.1 (hCount G A J hShape hInv hGeo.2.2.1)
  have hLin (w : Fin 2) (v : ℝ × ℝ) :
      I⁻¹ * ‖v‖ ≤ ‖linearDispersion A.shell w v‖ := by
    have h := A.A.symm.toContinuousLinearMap.le_opNorm (A.A v)
    change ‖A.A.symm (A.A v)‖ ≤ _ at h
    rw [A.A.symm_apply_apply] at h
    rw [adaptedLinearDispersion_norm, inv_mul_eq_div, div_le_iff₀ hI, mul_comm]
    exact h.trans (mul_le_mul hInv (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  have hCov := physicalT3_nativeTerminalCovariance_le_of_curvature G A J (u J).1 selected
    hH (inv_pos.mpr hI) hShape hNear hz hLin hCurv
  let subproj := finiteVolumeActiveModeProjection (Finset.univ.image act)
  have hSub : (Finset.univ.image act) ⊆ coefficientRgRetainedCutoffModes (physicalNativeShellChart A) J
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
        (G.flavorTwist (physicalNativeShellChart A)) ∘ G.grid) := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSupport a⟩
  have hJ : 0 < J := (by decide : 0 < (2 : ℕ)).trans_le hGeo.1
  obtain ⟨V, hV, hNorm, hIncoming⟩ :=
    physicalT3_nativeTerminalChart_of_regularPrepared G A u UV J hJ κ ρ hρ hz U hBalanced hProj
  have hRead := congrArg (ExteriorAlgebra.map subproj) hIncoming
  have hComp : subproj.comp (G.projection (physicalNativeShellChart A) J) = subproj :=
    finiteVolumeActiveModeProjection_comp _ _ hSub
  simp only [project, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hComp] at hRead
  refine ⟨m, act, hm, hAct, hCovSupport, hSupport, fun i => hCov (act (Fin.castAdd 2 i)), ?_⟩
  exact (hPrepared G A u J UV act hm hShape hInv hz hSupport hGeo.2.1 hGeo.2.2.1
    κ (ρ / 2) hκ (by linarith) V hV hRead).trans (mul_le_mul_of_nonneg_left hNorm hB)

end TiltedIsing.Impl.RG.Packet3

end
