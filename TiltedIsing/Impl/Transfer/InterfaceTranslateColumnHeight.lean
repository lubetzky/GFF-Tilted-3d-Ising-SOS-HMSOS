-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateHistory
public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderThirdStage
import TiltedIsing.Impl.Transfer.PhysicalSosSortingCovariance

/-! # Translation of third-stage reference heights -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface

/-- Translating a configuration with vertical fibre ends translates its column height. -/
theorem interfaceColumnHeight_translate (σ : Cube → Bool) (hσ : HasFiberEnds 2 σ)
    (u : Cube) (x : ℤ × ℤ) :
    TiltedIsing.columnHeight (physicalInterfaceCubeTranslate u σ) x =
      TiltedIsing.columnHeight σ (x.1 - u.1, x.2 - u.2.1) + u.2.2 := by
  rw [← charge_column_eq_columnHeight _ x]
  change charge (fun z => σ (x.1 - u.1, x.2 - u.2.1, z - u.2.2)) = _
  have he := charge_shift (fiber 2 σ (x.1 - u.1, x.2 - u.2.1, 0)) (hσ _) u.2.2
  rw [charge_column_eq_columnHeight σ (x.1 - u.1, x.2 - u.2.1)] at he
  exact he

/-- The anchor of a translated column shifts by the diagonal projection of the cube shift. -/
theorem interfaceColumnAnchorSite_translate (σ : Cube → Bool) (hσ : HasFiberEnds 2 σ)
    (u : Cube) (x : ℤ × ℤ) :
    interfaceColumnAnchorSite (TiltedIsing.columnHeight (physicalInterfaceCubeTranslate u σ))
        (x + (u.1, u.2.1)) =
      interfaceColumnAnchorSite (TiltedIsing.columnHeight σ) x + diagProj u := by
  unfold interfaceColumnAnchorSite diagProj
  rw [interfaceColumnHeight_translate σ hσ u]
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right]
  ext <;> simp <;> ring

/-- Translating a defect column and its reference height preserves its transition record. -/
theorem interfaceColumnTransitionData_translate (σ : Cube → Bool) (u : Cube)
    (x : ℤ × ℤ) (h : ℤ) :
    interfaceColumnTransitionDataOf
      (fun k => physicalInterfaceCubeTranslate u σ
        ((x + (u.1, u.2.1)).1, (x + (u.1, u.2.1)).2, k)) (h + u.2.2) =
      interfaceColumnTransitionDataOf (fun k => σ (x.1, x.2, k)) h := by
  convert interfaceColumnTransitionDataOf_shift (fun k => σ (x.1, x.2, k)) h u.2.2 using 1 <;>
    simp [physicalInterfaceCubeTranslate, Prod.sub_def]

end TiltedIsing.Impl.Transfer
