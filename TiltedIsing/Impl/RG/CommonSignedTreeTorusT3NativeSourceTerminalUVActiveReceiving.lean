-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetPin
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalActivePrepared
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct

/-! # Removal of the hard UV receiving masks under the active test -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

private theorem uvGeneratorMap_ext {n : ℕ} {L R : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n}
    (hBlack : ∀ i, L (blackVector i) = R (blackVector i))
    (hWhite : ∀ i, L (whiteVector i) = R (whiteVector i)) : L = R := by
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro i
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val, hi⟩
    have he : (Pi.basisFun ℂ (Fin (2 * n))) i = blackVector j := by
      rw [Pi.basisFun_apply]
      rfl
    rw [he]
    exact hBlack j
  · let j : Fin n := ⟨i.val - n, by omega⟩
    have he : (⟨n + j.val, by omega⟩ : Fin (2 * n)) = i := by
      apply Fin.ext
      change n + (i.val - n) = i.val
      omega
    rw [Pi.basisFun_apply, ← he]
    exact hWhite j

private theorem uvDiagonal_comp_active_comm {n : ℕ} (d : Fin n → ℂ) (S : Finset (Fin n)) :
    (physicalTorusFieldDiagonalScaling d).comp (finiteVolumeActiveModeProjection S) =
      (finiteVolumeActiveModeProjection S).comp (physicalTorusFieldDiagonalScaling d) := by
  have hBlack (i : Fin n) :
      physicalTorusFieldDiagonalScaling d (finiteVolumeActiveModeProjection S (blackVector i)) =
        finiteVolumeActiveModeProjection S (physicalTorusFieldDiagonalScaling d (blackVector i)) := by
    by_cases hi : i ∈ S <;> simp [hi, physicalTorusFieldDiagonalScaling_black]
  have hWhite (i : Fin n) :
      physicalTorusFieldDiagonalScaling d (finiteVolumeActiveModeProjection S (whiteVector i)) =
        finiteVolumeActiveModeProjection S (physicalTorusFieldDiagonalScaling d (whiteVector i)) := by
    by_cases hi : i ∈ S <;> simp [hi, physicalTorusFieldDiagonalScaling_white]
  exact uvGeneratorMap_ext hBlack hWhite

private theorem uvReceiver_masks_comp {n m : ℕ}
    (active native outer R : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (f : GeneratorSpace m →ₗ[ℂ] GeneratorSpace n)
    (hNative : active.comp native = active) (hOuter : active.comp outer = active)
    (hR : R.comp outer = outer.comp R) :
    active.comp (native.comp ((R.comp outer).comp f)) = (active.comp R).comp f := by
  rw [hR]
  calc
    _ = ((active.comp native).comp outer).comp (R.comp f) := by
      simp only [LinearMap.comp_assoc]
    _ = active.comp (R.comp f) := by rw [hNative, hOuter]
    _ = _ := (LinearMap.comp_assoc f R active).symm

/-- Under the active terminal test at shell zero, the inverse jet factor
can act on the original site lift without either of the hard receiving
masks. The native active modes lie on the outer plateau. -/
theorem physicalT3_uvRetainedSiteMap_comp_active_eq_unmasked
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {m : ℕ} (I : Fin m ↪ Fin G.modes)
    (hSupport : ∀ i, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) (I i)) ≠ 0) :
    let D := physicalNativeShellChart (movingNativeChart O)
    let active := finiteVolumeActiveModeProjection (Finset.univ.image I)
    let R := physicalTorusFieldDiagonalScaling fun i => (physicalTorusUVJetFactor G S O 0 i)⁻¹
    let f := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) G.sites G.grid D.shell.p)
    let lift := physicalTorusUVSiteLift cut G.twist r G.sites
    active.comp (physicalTorusUVRetainedSiteMap G S O cut r G.sites 0) =
      (active.comp R).comp (f.comp lift) := by
  classical
  intro D active R f lift
  have hActive : active.comp (G.projection D 0) = active := by
    dsimp only [active, CoefficientRgSampledPhysicalGrid.projection]
    apply finiteVolumeActiveModeProjection_comp
    intro i hi
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSupport l⟩
  have hOuter : active.comp (G.projection O 0) = active := by
    calc
      _ = active.comp ((G.projection D 0).comp (G.projection O 0)) := by
        rw [← LinearMap.comp_assoc, hActive]
      _ = active := by rw [physicalT3_uvNativeProjection_comp_outer G O, hActive]
  have hROuter : R.comp (G.projection O 0) = (G.projection O 0).comp R :=
    uvDiagonal_comp_active_comm _ _
  change active.comp ((G.projection D 0).comp ((R.comp (G.projection O 0)).comp (f.comp lift))) = _
  exact uvReceiver_masks_comp active (G.projection D 0) (G.projection O 0) R (f.comp lift)
    hActive hOuter hROuter

/-- A smooth outer cutoff can be inserted in the mask-free site substitution
without changing any of the terminal tests on the native support. -/
theorem physicalT3_uvRetainedSiteMap_comp_active_eq_smooth
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {m : ℕ} (I : Fin m ↪ Fin G.modes)
    (hSupport : ∀ i, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) (I i)) ≠ 0) :
    let D := physicalNativeShellChart (movingNativeChart O)
    let active := finiteVolumeActiveModeProjection (Finset.univ.image I)
    let R := physicalTorusFieldDiagonalScaling fun i => (physicalTorusUVJetFactor G S O 0 i)⁻¹
    let smooth := physicalTorusFieldDiagonalScaling fun i =>
      (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G (movingNativeChart O) i) : ℂ)
    let f := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) G.sites G.grid D.shell.p)
    let lift := physicalTorusUVSiteLift cut G.twist r G.sites
    active.comp (physicalTorusUVRetainedSiteMap G S O cut r G.sites 0) =
      ((active.comp smooth).comp R).comp (f.comp lift) := by
  classical
  intro D active R smooth f lift
  let χ (i : Fin G.modes) : ℂ :=
    adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G (movingNativeChart O) i)
  have hPlateau (i : Fin G.modes) (hi : i ∈ Finset.univ.image I) : χ i = 1 := by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi
    simp only [χ, movingNativeChart_outer_plateau O 0 _ (hSupport l), Complex.ofReal_one]
  have hSmooth : active.comp smooth = active := by
    apply uvGeneratorMap_ext
    · intro i
      change active (physicalTorusFieldDiagonalScaling χ (blackVector i)) = active (blackVector i)
      rw [physicalTorusFieldDiagonalScaling_black, map_smul]
      by_cases hi : i ∈ Finset.univ.image I
      · rw [hPlateau i hi, one_smul]
      · simp only [active, finiteVolumeActiveModeProjection_black, ite_eq_right hi, smul_zero]
    · intro i
      change active (physicalTorusFieldDiagonalScaling χ (whiteVector i)) = active (whiteVector i)
      rw [physicalTorusFieldDiagonalScaling_white, map_smul]
      by_cases hi : i ∈ Finset.univ.image I
      · rw [hPlateau i hi, one_smul]
      · simp only [active, finiteVolumeActiveModeProjection_white, ite_eq_right hi, smul_zero]
  rw [hSmooth]
  exact physicalT3_uvRetainedSiteMap_comp_active_eq_unmasked G S O cut r I hSupport

end TiltedIsing.Impl.RG.Packet3
