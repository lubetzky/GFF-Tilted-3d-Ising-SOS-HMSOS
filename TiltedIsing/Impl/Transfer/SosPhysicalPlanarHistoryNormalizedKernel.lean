-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryRadiusConsistency
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmAveraging

/-! # Fixed-radius laws for the consistent SOS code

The normalized kernel depends only on the finite tiling patch. The
same normalization on actual periodic atoms preserves the source
annealed bound for every reference-dependent event.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

local instance sosHistoryNormalizedKernelInstance1 (n a b : ℕ+) : Fintype (RootingVolumeTorusTiling n a b) := Fintype.ofFinite _
local instance sosHistoryNormalizedKernelInstance2 {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- The finite tiling patch supplies the complete normalized window kernel. -/
def sosPlanarNormalizedHistoryKernel {n a b : ℕ+} {β : ℝ}
    (hβ : sosPlanarKernelThreshold ≤ β) (B : SosEnlargedCoefficientScales n a b β)
    (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling)
    (A : Finset HexVertex) : PMF SosPlanarHistoryObservation :=
  (sosPlanarHistoryCodeKernel hβ B Ω hΩ A).map
    (sosNormalizePlanarHistoryObservation (sosPlanarWindowReference Ω hΩ) ∘
      SosPlanarHistoryObservation.ofCodes)

/-- The fixed-radius comparison uses one normalized kernel for every
periodic volume having the same tiling patch. -/
theorem sosPlanarNormalizedHistoryKernel_eq_of_commonPatch {β : ℝ}
    (hβ : sosPlanarKernelThreshold ≤ β)
    {n₁ a₁ b₁ n₂ a₂ b₂ : ℕ+}
    (B₁ : SosEnlargedCoefficientScales n₁ a₁ b₁ β)
    (B₂ : SosEnlargedCoefficientScales n₂ a₂ b₂ β)
    (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling)
    (A : Finset HexVertex) :
    sosPlanarNormalizedHistoryKernel hβ B₁ Ω hΩ A =
      sosPlanarNormalizedHistoryKernel hβ B₂ Ω hΩ A := by
  unfold sosPlanarNormalizedHistoryKernel
  rw [sosPlanarHistoryCodeKernel_eq_of_commonPatch hβ B₁ B₂ Ω hΩ A]

/-- The finite set of histories in a cutoff produces no failed observation. -/
theorem sosPlanarNormalizedHistoryKernel_none {n a b : ℕ+} {β : ℝ}
    (hβ : sosPlanarKernelThreshold ≤ β) (B : SosEnlargedCoefficientScales n a b β)
    (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling)
    (A : Finset HexVertex) :
    (sosPlanarNormalizedHistoryKernel hβ B Ω hΩ A).toMeasure
      {(none : SosPlanarHistoryObservation)} = 0 := by
  let g := sosNormalizePlanarHistoryObservation (sosPlanarWindowReference Ω hΩ) ∘
    SosPlanarHistoryObservation.ofCodes
  let E : Set SosPlanarHistoryObservation := {none}
  change ((sosPlanarHistoryCodeKernel hβ B Ω hΩ A).map g).toMeasure E = 0
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable g) (show MeasurableSet E from
    MeasurableSet.of_discrete)]
  have h : g ⁻¹' E = ∅ := by
    ext d
    change (some (d.image (SosPlanarHistoryCode.normalize (sosPlanarWindowReference Ω hΩ))) =
      (none : Option (Finset SosPlanarHistoryCode))) ↔ _
    simp
  rw [h, measure_empty]

/-- Restricting a fixed-cutoff kernel to a smaller query gives exactly
that query's kernel at the same cutoff. -/
theorem sosPlanarNormalizedHistoryKernel_subwindow {n a b : ℕ+} {β : ℝ}
    (hβ : sosPlanarKernelThreshold ≤ β) (B : SosEnlargedCoefficientScales n a b β)
    (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling)
    {A W : Finset HexVertex} (hAW : A ⊆ W) :
    (sosPlanarNormalizedHistoryKernel hβ B Ω hΩ W).map (sosRestrictPlanarHistoryObservation A) =
      sosPlanarNormalizedHistoryKernel hβ B Ω hΩ A := by
  unfold sosPlanarNormalizedHistoryKernel sosPlanarHistoryCodeKernel sosPlanarRestrictedKernel
  simp only [PMF.map_comp]
  congr 1
  funext x
  simp only [Function.comp_apply, ← sosNormalizePlanarHistoryObservation_restrict]
  exact congrArg (sosNormalizePlanarHistoryObservation (sosPlanarWindowReference Ω hΩ))
    (congrArg SosPlanarHistoryObservation.ofCodes
      (sosPlanarWindowHistoryCodes_subwindow β Ω hΩ x hAW))

end
end TiltedIsing.Impl.Transfer
end
