-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryNormalizedKernel
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAtomPatchAgreement

/-! # A single SOS radius kernel on finite reference indicators -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- Retain the selected tiles in one finite reference record. -/
def sosHistoryPatchTiles (E : Finset (HexVertex × HexVertex)) (x : E → Bool) :
    Finset (HexVertex × HexVertex) :=
  Finset.filterMap (fun e : E => if x e then some e.val else none) E.attach (by
    intro e f g he hf
    apply Subtype.ext
    change (if x e then some e.val else none) = some g at he
    change (if x f then some f.val else none) = some g at hf
    split at he <;> split at hf
    · exact (Option.some.inj he).trans (Option.some.inj hf).symm
    all_goals contradiction)

private theorem sosHistoryPatchTiles_restrict
    (E : Finset (HexVertex × HexVertex)) (x : (HexVertex × HexVertex) → Bool) :
    sosHistoryPatchTiles E (E.restrict x) = E.filter (fun e => x e = true) := by
  ext a
  rw [sosHistoryPatchTiles, Finset.mem_filterMap, Finset.mem_filter]
  constructor
  · rintro ⟨⟨e, he⟩, _, ha⟩
    change (if x e then some e else none) = some a at ha
    split at ha
    · obtain rfl : e = a := Option.some.inj ha
      exact ⟨he, by assumption⟩
    · contradiction
  · rintro ⟨ha, hx⟩
    exact ⟨⟨a, ha⟩, Finset.mem_attach _ _, by simp [hx]⟩

/-- A single normalized kernel on the finite query, with the same law
on every extendable patch of the actual planar tiling. -/
def sosHistoryPatchKernel {n a b : ℕ+} {β : ℝ}
    (hβ : sosPlanarKernelThreshold ≤ β) (B : SosEnlargedCoefficientScales n a b β)
    (E : Finset (HexVertex × HexVertex)) (A : Finset HexVertex) (x : E → Bool) :
    PMF SosPlanarHistoryObservation :=
  let Ω := sosHistoryPatchTiles E x
  if h : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling then
    sosPlanarNormalizedHistoryKernel hβ B Ω h A
  else PMF.pure SosPlanarHistoryObservation.failed

/-- The raw reference field records the matching tiles of the actual
complete SOS history reference. -/
theorem sosHistoryReferenceEdgeField_iff {n a b : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (e : HexVertex × HexVertex) :
    hmsosPhysicalReferenceEdgeField M e = true ↔
      e ∈ surfacePlaquetteImage (sosPhysicalImageReference M).val := by
  let H := diagonalTilingVolumeLift n a b M.1 M.2
  let hH := (diagonalTilingVolumeLift_rootingT1 n a b M.1 M.2).1
  have hM : rootingT1TorusTiling n a b H hH = M.val :=
    (rooting_volume_charge_and_bijection n a b).2.2.1 M.1 M.2 |>.2.2
  change decide (e ∈ surfacePlaquetteImage
    (matchingSurface (hmsosMatchingForgetPeriods (physicalMatchingEquiv n a b M.val)))) =
      true ↔ e ∈ surfacePlaquetteImage (rootingT1Config H)
  rw [hmsosMatchingForgetPeriods_surface, ← hM, physicalMatchingEquiv_rootingT1TorusTiling,
    rootingT1PeriodicMatching_surfaceImage]
  exact decide_eq_true_iff

/-- The finite indicator query recovers the actual periodic chart on
each reference atom, even when the common kernel uses different period
parameters to exhibit its normalization. -/
theorem sosHistoryPatchKernel_eq_on_reference {n a b n' a' b' : ℕ+} {β ρ : ℝ}
    {o : DiagonalPoint} (hβ : sosPlanarKernelThreshold ≤ β)
    (B : SosEnlargedCoefficientScales n a b β)
    (B' : SosEnlargedCoefficientScales n' a' b' β)
    (M : RootingVolumeTorusTiling n' a' b')
    (C : SosPhysicalRadiusHistoryChart (sosPhysicalImageReference M) β ρ o)
    (A : Finset HexVertex) :
    sosHistoryPatchKernel hβ B (sosPlanarRadiusTiles o ρ) A
      ((sosPlanarRadiusTiles o ρ).restrict (hmsosPhysicalReferenceEdgeField M)) =
      sosPlanarNormalizedHistoryKernel hβ B' C.tiles
        ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
          C.inReference⟩ A := by
  have hpatch : sosHistoryPatchTiles (sosPlanarRadiusTiles o ρ)
      ((sosPlanarRadiusTiles o ρ).restrict (hmsosPhysicalReferenceEdgeField M)) = C.tiles := by
    rw [sosHistoryPatchTiles_restrict, C.tiles_eq_planarFilter (sosPhysicalImageReference_monotone M)]
    ext e
    simp only [Finset.mem_filter, sosHistoryReferenceEdgeField_iff]
  unfold sosHistoryPatchKernel
  dsimp only
  rw [hpatch]
  let h : ∃ φ : PlanarFootprintReference, (C.tiles : Set _) ⊆ φ.tiling :=
    ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
      C.inReference⟩
  rw [dite_eq_left h]
  exact sosPlanarNormalizedHistoryKernel_eq_of_commonPatch hβ B B' C.tiles h A

end
end TiltedIsing.Impl.Transfer
end
