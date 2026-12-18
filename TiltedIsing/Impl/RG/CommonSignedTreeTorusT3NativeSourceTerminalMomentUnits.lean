-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybrid
import all TiltedIsing.Impl.RG.DiracParityFullQuartic

/-! # Moment units of the active terminal source difference -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

open scoped FirstSourceGaussianBanach

/-- Undo the field division on a positive-shell prepared difference, then
restrict to the active terminal modes. Both moments use the same reference
kinetic term and the same scalar field scale. The result is the projected
incoming difference in D2 (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem physicalT3_nativeTerminalMomentDifference_eq_of_regularPrepared
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV₀ UV₁ : Algebra G.modes) (J : ℕ) (hJ : J ≠ 0)
    (hz : 1 + KernelChart.z (u J).1 ≠ 0)
    {m : ℕ} (I : Fin (m + 2) ↪ Fin G.modes)
    (hSupport : ∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (I i)) ≠ 0) :
    let D := physicalNativeShellChart A
    let F := (1 + KernelChart.z (u J).1) ^ (-(1 / 2 : ℂ))
    let read := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
    let undo := ExteriorAlgebra.map
      ((diracScalarGeneratorMap F⁻¹ id id).comp (G.projection D J))
    let U (UV : Algebra G.modes) :=
      let Y := physicalT3RegularMoment G A u UV J
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y)
    read (undo (physicalT3NativeRegularPrepared G A u UV₁ J -
        physicalT3NativeRegularPrepared G A u UV₀ J)) = read (U UV₁ - U UV₀) := by
  classical
  intro D F read undo U
  let P := finiteVolumeActiveModeProjection (Finset.univ.image I)
  let field (c : ℂ) := diracScalarGeneratorMap (n := G.modes) c id id
  let K := Matrix.diagonal fun i =>
    -KernelChart.z (u J).1 * linearDispersion A.shell (G.grid i).1
      (physicalT3NativeMomentum G A i)
  have hF : F ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
  have hProj : P.comp (G.projection D J) = P := by
    unfold P CoefficientRgSampledPhysicalGrid.projection
    apply finiteVolumeActiveModeProjection_comp
    intro i hi
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSupport l⟩
  have hComp : (P.comp ((field F⁻¹).comp (G.projection D J))).comp (field F) = P := by
    simp only [field, diracScalarGeneratorMap, gaussianGeneratorMap_id,
      LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id,
      hProj, smul_smul, mul_inv_cancel₀ hF, one_smul]
  have hPrepared (UV : Algebra G.modes) :
      physicalT3NativeRegularPrepared G A u UV J =
        ExteriorAlgebra.map (field F) (U UV + bilinearForm G.modes K) := by
    unfold physicalT3NativeRegularPrepared
    rw [ite_eq_right hJ]
  rw [hPrepared UV₁, hPrepared UV₀, ← map_sub, add_sub_add_right_eq_sub]
  change (ExteriorAlgebra.map P) ((ExteriorAlgebra.map
    ((field F⁻¹).comp (G.projection D J)))
    ((ExteriorAlgebra.map (field F)) (U UV₁ - U UV₀))) = _
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, hComp]

end TiltedIsing.Impl.RG.Packet3
