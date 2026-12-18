-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateDefect
public import TiltedIsing.Impl.Interface.ComponentRestrictedPatch

/-! # Translation of rebased defect patches -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Rebasing a translated family onto a translated reference commutes with translation. -/
theorem rebaseAxisDefectPatch_translate {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ φ' : Cube → Bool} (u : Cube) (hφ : φ' = physicalInterfaceCubeTranslate u φ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) (hF : AxisDefectFamilySeparated F)
    (τ : Cube → Bool) :
    rebaseAxisDefectPatch (interfaceTranslateDefectFamily u hφ F)
      (interfaceTranslateDefectFamily_separated u hφ F hF)
      (physicalInterfaceCubeTranslate u τ) =
        physicalInterfaceCubeTranslate u (rebaseAxisDefectPatch F hF τ) := by
  funext c
  have hmem : (∃ d ∈ interfaceTranslateDefectFamily u hφ F,
      axisPlanePoint i c ∈ axisSupportLift i d.support) ↔
      ∃ d ∈ F, axisPlanePoint i (c - u) ∈ axisSupportLift i d.support := by
    constructor
    · rintro ⟨d, hd, hs⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      refine ⟨e, he, ?_⟩
      rw [interfaceTranslateAxisDefect_support, mem_axisSupportLift_interfaceTranslate,
        ← interfaceAxisPlanePoint_sub] at hs
      exact hs
    · rintro ⟨d, hd, hs⟩
      refine ⟨interfaceTranslateAxisDefect u hφ d, Finset.mem_image_of_mem _ hd, ?_⟩
      rw [interfaceTranslateAxisDefect_support, mem_axisSupportLift_interfaceTranslate,
        ← interfaceAxisPlanePoint_sub]
      exact hs
  change rebaseAxisDefectPatch _ _ _ c = rebaseAxisDefectPatch F hF τ (c - u)
  unfold rebaseAxisDefectPatch
  by_cases hs : ∃ d ∈ F, axisPlanePoint i (c - u) ∈ axisSupportLift i d.support
  · rw [if_pos hs, if_pos (hmem.mpr hs)]
    exact congrFun (combineAxisDefectFamily_interfaceTranslate u hφ F hF) c
  · rw [if_neg hs, if_neg (fun h => hs (hmem.mp h))]
    rfl

end
end TiltedIsing.Impl.Interface
