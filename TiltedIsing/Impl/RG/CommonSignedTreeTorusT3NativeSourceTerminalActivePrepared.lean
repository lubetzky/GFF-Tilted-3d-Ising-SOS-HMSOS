-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalPreparedStatementD2

/-! # Restriction of the prepared source difference to active terminal modes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The regular-shell readout of the prepared difference gives its active
readout whenever every selected terminal mode is in the regular cutoff. -/
theorem physicalT3_nativeTerminalActivePrepared_eq_of_regularReadout
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV₀ UV₁ P : Algebra G.modes) (J : ℕ)
    {m : ℕ} (I : Fin (m + 2) ↪ Fin G.modes)
    (hSupport : ∀ i, nativeAdaptedInfraredCutoff A J
      (physicalT3NativeMomentum G A (I i)) ≠ 0) :
    let regular := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) J)
    let active := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
    regular (physicalT3NativeRegularPrepared G A u UV₁ J) -
      regular (physicalT3NativeRegularPrepared G A u UV₀ J) = regular P →
    active (physicalT3NativeRegularPrepared G A u UV₁ J -
      physicalT3NativeRegularPrepared G A u UV₀ J) = active P := by
  classical
  intro regular active hRead
  have hComp : (finiteVolumeActiveModeProjection (Finset.univ.image I)).comp
        (G.projection (physicalNativeShellChart A) J) =
      finiteVolumeActiveModeProjection (Finset.univ.image I) := by
    unfold CoefficientRgSampledPhysicalGrid.projection
    apply finiteVolumeActiveModeProjection_comp
    intro i hi
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSupport l⟩
  rw [← map_sub] at hRead
  have h := congrArg active hRead
  dsimp only [active, regular] at h
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hComp] at h
  exact h

end TiltedIsing.Impl.RG.Packet3
