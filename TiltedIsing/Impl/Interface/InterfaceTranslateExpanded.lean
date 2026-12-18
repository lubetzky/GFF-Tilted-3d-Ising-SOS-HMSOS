-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateProjection
public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprints

/-! # Translation of the data-level expanded footprint -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Translating both configurations translates their disagreement set. -/
theorem interfaceTranslate_disagreement (u : Cube) (a b : Cube → Bool) :
    {c | physicalInterfaceCubeTranslate u a c ≠ physicalInterfaceCubeTranslate u b c} =
      (fun c => c + u) '' {c | a c ≠ b c} := by
  ext c
  constructor
  · intro h
    exact ⟨c - u, h, sub_add_cancel c u⟩
  · rintro ⟨d, hd, rfl⟩
    simpa [physicalInterfaceCubeTranslate] using hd

/-- Expanded-footprint construction commutes with simultaneous translation of all its data. -/
theorem interfaceExpandedFootprintFromData_translate (u : Cube) (φ : Cube → Bool)
    (P : Set OrientedReferenceFace) (H S I : Cube → Bool) :
    interfaceExpandedFootprintFromData (physicalInterfaceCubeTranslate u φ)
      (orientedFaceShift u '' P) (physicalInterfaceCubeTranslate u H)
      (physicalInterfaceCubeTranslate u S) (physicalInterfaceCubeTranslate u I) =
        orientedFaceShift u '' interfaceExpandedFootprintFromData φ P H S I := by
  unfold interfaceExpandedFootprintFromData
  rw [interfaceTranslate_disagreement, interfaceTranslate_disagreement,
    interfaceTranslate_disagreement, projectedFootprintTriangleSupport_translate,
    projectCubeSet_translate, projectCubeSet_translate, projectCubeSet_translate]
  have h (A B : Set HexVertex) :
      interfaceTranslateHexSet (diagProj u) (A ∪ B) =
        interfaceTranslateHexSet (diagProj u) A ∪ interfaceTranslateHexSet (diagProj u) B := by
    ext v
    simp only [interfaceTranslateHexSet, Set.mem_setOf_eq, Set.mem_union, or_and_right,
      exists_or]
  rw [← h, ← h, ← h]
  exact interfaceReferenceTilingClosure_translate φ _ u

end
end TiltedIsing.Impl.Interface
