-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.Reference.GMT17TwoBlockGrassmann
import all TiltedIsing.Impl.Reference.ReceivingContractions
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead

/-! # Field division on a signed transfer word -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Rescaling the measure by the field factor of its degree reads exactly
as exterior field rescaling. The same rescaled measure enters the mass
bound and the tested receiving graph. -/
theorem finiteWindowTransferWord_rescale
    (window : Window) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] (d : ℂ) :
    finiteWindowTransferWord window β dirs q (d^(f/2) • U) =
      rescaleEven d (finiteWindowTransferWord window β dirs q U) := by
  classical
  refine (basis _).ext_elem fun u => ?_
  change (basis _).coord u (finiteWindowTransferWord window β dirs q (d^(f/2) • U)) =
    (basis _).coord u (rescaleEven d (finiteWindowTransferWord window β dirs q U))
  rw [finiteWindowTransferWord_coord_smul, coord_rescaleEven]
  by_cases h : u.card = f
  · rw [h]
  · rw [finiteWindowTransferWord_coord_eq_zero_of_card_ne window β dirs q U u h, mul_zero, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
