-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedEstimateD2

/-! # Incoming terminal mixed rows of the D2 estimate -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The terminal clause (T) of D2, on the actual normalized incoming regular
moment. The mixed-kernel estimate of Lemma 5.36 [`lem:finite-size-source-kernels`] keeps derivative
weights. fixes the mode-count bound before the constants and restricts
the projection to active modes in the cutoff support at the stop. -/
@[expose] def PhysicalT3NativeTerminalMixedRowsD2 {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes) (J b' : ℕ) (r C : ℝ) : Prop :=
  let s := infraredScale (physicalNativeShellChart A).shell
  ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let U (Y : Algebra G.modes) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y)
    let fin := U (physicalT3RegularMoment G A u (UV X) J) -
      U (physicalT3RegularMoment G A u (UV 0) J)
    ∀ {m : ℕ} (I : Fin (m + 2) ↪ Fin G.modes), m ≤ b' →
      (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (I i)) ≠ 0) →
      ∃ (R : Fin (m + 2) → Type) (_ : ∀ k, Fintype (R k)) (K : ∀ k, R k → ℂ)
        (w : ∀ k, R k → Fin (2 * (k.val + 1)) →
          JetLeg × (HexCoord ⧸ torusFirstStepModePeriodLattice T)),
        let ψ k i j := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
          (finiteVolumeBBFGridField Γ G.grid) (w k i j).1.1 (w k i j).1.2 (w k i j).2
        let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
        (∀ k i, InfraredBalancedLabels (fun j => (w k i j).1.1)) ∧
        project fin =
          project (∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (ψ k i)) ∧
        ∀ k, (∑ i, s J ^ jetWordOrder (fun j => (w k i j).1) * ‖K k i‖) ≤
          C * s J ^ (1 / 2 - (k.val + 1 : ℝ))

/-- Extract the terminal clause from the full D2 estimate. -/
theorem physicalT3_nativeTerminalMixedRowsD2_of_markedEstimateD2
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (J b' : ℕ) (r L b c C : ℝ)
    (hEst : PhysicalT3NativeSourcedMarkedEstimateD2 G A u UV Pin J b' r L b c C) :
    PhysicalT3NativeTerminalMixedRowsD2 G A u UV J b' r C :=
  hEst.2.1

/-- Read the small incoming terminal difference from clause (T) by itself. -/
theorem physicalT3_nativeTerminalPrepared_sub_le_of_terminalMixedRowsD2
    (b' : ℕ) (H lo I : ℝ) (hlo : 0 < lo) :
    ∃ B ≥ (0 : ℝ), ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
      (J : ℕ) (r C : ℝ), 0 ≤ C → PhysicalT3NativeTerminalMixedRowsD2 G A u UV J b' r C →
      ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
      ∀ {m : ℕ} (Iact : Fin (m + 2) ↪ Fin G.modes),
      m ≤ b' → rgTorusShapeNorm T ≤ H → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
      ‖KernelChart.z (u J).1‖ ≤ 1 / 4 →
      (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (Iact i)) ≠ 0) →
      lo ≤ (T.scale : ℝ) * infraredScale (physicalNativeShellChart A).shell J →
      ‖physicalT3NativeTerminalPrepared G A u J (UV X) Iact -
        physicalT3NativeTerminalPrepared G A u J (UV 0) Iact‖ ≤
        B * C * infraredScale (physicalNativeShellChart A).shell J ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB, hRead⟩ := physicalT3_nativeTerminalPrepared_sub_le_of_fixedSourceRows b' H lo I hlo
  refine ⟨B, hB, ?_⟩
  intro T G A u E UV J r C hC hRows X hX m Iact hm hShape hInv hz hSupport hLo
  obtain ⟨R, hR, K, w, hbal, hread, hmass⟩ := hRows X hX Iact hm hSupport
  exact hRead G A u J (UV 0) (UV X) Iact hm hShape hInv hz hSupport hLo C hC
    R K w hbal hread hmass

end

end TiltedIsing.Impl.RG.Packet3
