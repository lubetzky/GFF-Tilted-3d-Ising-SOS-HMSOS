-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateLowerPieces
public import TiltedIsing.Impl.Interface.InterfaceTranslateHistory
public import TiltedIsing.Impl.Transfer.InterfaceTranslateTiles

/-! # Identification of the two translations of lower histories -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The general-vector translation and the existing SOS shift describe the same two-step history. -/
theorem interfaceTranslateTwoStep_heq_sosShift
    {n a b : ℕ+} {φ φ' : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hφ' : IsMonotoneSurface φ'.1}
    (u : Cube) (h : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (H : twoStepHistory n a b φ hφ) :
    HEq (interfaceTranslateTwoStep (hφ0' := hφ') u h H) (sosLocalityHistoryShift (-u) H) := by
  have he : φ' = sosLocalitySurfaceShift (-u) φ := by
    apply Subtype.ext
    rw [h]
    funext c
    simp [physicalInterfaceCubeTranslate, sosLocalitySurfaceShift, sosLocalitySpinShift, sub_eq_add_neg]
  cases he
  apply heq_of_eq
  apply sosSmallLocality_history_eq_of_surfaces_eq
  · funext c
    simp [interfaceTranslateTwoStep, physicalInterfaceCubeTranslate, sosLocalityHistoryShift,
      sosLocalitySpinShift, sub_eq_add_neg]
  · funext c
    simp [interfaceTranslateTwoStep, physicalInterfaceCubeTranslate, sosLocalityHistoryShift,
      sosLocalitySpinShift, sub_eq_add_neg]

/-- The SOS and interface conventions use the same quotient tile shift. -/
theorem interfacePeriodicTileShift_eq_sos (n a b : ℕ+) (u : Cube) :
    periodicTileShift n a b (diagProj u) = sosPeriodicTileTranslate n a b (-diagProj (-u)) := by
  have hu : -diagProj (-u) = diagProj u := by
    rcases u with ⟨x, y, z⟩
    ext <;> simp [diagProj] <;> ring
  rw [hu]
  rfl

end
end TiltedIsing.Impl.Transfer
