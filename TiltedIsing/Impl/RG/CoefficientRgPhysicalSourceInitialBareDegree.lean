-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingGlobalDefect
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareTerm
import TiltedIsing.Impl.Grassmann.ExpAdd

/-! # The field degree of the original bare source -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

/-- A nonempty bare-source output has exactly two slow fields
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). The two rows remain in the order used by the
physical exterior coefficient. -/
theorem torusFirstTrees_movingMarkedPlanarTerm_singleton_eq_zero_of_card
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (E : TorusFirstTreesPlanarSourceEdge) {d : ℕ} (site : Fin d → HexCoord)
    (U : Finset (Fin (2 * d))) (hU : U.Nonempty) (hdeg : U.card ≠ 2) :
    torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U ⟨0, fun _ => .inr E⟩ = 0 := by
  rw [torusFirstTrees_movingMarkedPlanarTerm_singleton_nonempty _ _ _ _ _ _ _ _ _ _ _ hU]
  dsimp only
  apply mul_eq_zero_of_right
  let S : Fin 1 → SelectedPatchSupport 1 0 := fun _ => firstSourceFreePatch E.toFirstSourceEdge
  let ext := firstStepFamilyPatchOriginalExternal S K q c site
  let v : Fin 2 → GeneratorSpace d := ![ext (⟨0, 0⟩, true), ext (⟨0, 0⟩, false)]
  have hword : ExteriorAlgebra.ιMulti ℂ 2 v =
      ExteriorAlgebra.ι ℂ (ext (⟨0, 0⟩, true)) * ExteriorAlgebra.ι ℂ (ext (⟨0, 0⟩, false)) := by
    simp [v, ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
  change (monomialBasis d).coord U
    (ExteriorAlgebra.ι ℂ (ext (⟨0, 0⟩, true)) * ExteriorAlgebra.ι ℂ (ext (⟨0, 0⟩, false))) = 0
  rw [← hword]
  exact monomialBasis_repr_eq_zero_of_mem_exteriorPower _
    (ExteriorAlgebra.ιMulti_range _ _ ⟨v, rfl⟩) U (Ne.symm hdeg)

/-- The signed bare single-edge coefficient on global physical supports has
no positive field degree other than two (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). This statement
is independent of a chosen output window. -/
theorem movingFirstStepBareSingleEdge_eq_zero_of_card
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) (U : Finset FieldOccurrence)
    (hU : U.Nonempty) (hdeg : U.card ≠ 2) :
    movingFirstStepBareSingleEdge A β ξ K q L M sites E U = 0 := by
  classical
  by_cases hphys : FirstTreePhysicalSupport U
  · let d := firstTreeSupportWindowSize sites U
    let J := firstTreeWindowLabels sites d U
    have himage : J.image (firstTreeWindowOutput sites d) = U :=
      firstTreeWindowLabels_image sites d U (firstTreePhysicalSupport_subset_window sites U hphys)
    have hJ : J.Nonempty := Finset.Nonempty.of_image (himage.symm ▸ hU)
    have hcard : J.card = U.card := by
      rw [← himage, Finset.card_image_of_injective _ (firstTreeWindowOutput_injective sites d)]
    rw [movingFirstStepBareSingleEdge, ite_eq_left hphys]
    change initialEndpoint_supportSign sites U *
      torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M 1 E
        (firstTreeWindowSite sites d) J ⟨0, fun _ => .inr E⟩ = 0
    rw [torusFirstTrees_movingMarkedPlanarTerm_singleton_eq_zero_of_card _ _ _ _ _ _ _ _ _ _ _
      hJ (hcard ▸ hdeg), mul_zero]
  · simp [movingFirstStepBareSingleEdge, hphys]

end TiltedIsing.Impl.RG
