-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryWitness

/-! # A uniform witness constant for auxiliary interface fat coefficients -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge

/-- The exceptional-class rate of the auxiliary row cover. The original
row incidences have multiplicity at most seventy-five (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
noncomputable def interfaceAuxiliaryExceptionalConstant : ℝ :=
  Classical.choose exceptionalClasses_bound_of_length_sum.{0} * 75

theorem interfaceAuxiliaryExceptionalConstant_pos : 0 < interfaceAuxiliaryExceptionalConstant :=
  mul_pos (Classical.choose_spec exceptionalClasses_bound_of_length_sum.{0}).1 (by norm_num)

/-- A common constant covering both the remainder and exceptional
classes of the fat coefficients (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
noncomputable def interfaceAuxiliaryFatWitnessConstant : ℝ :=
  max 40 interfaceAuxiliaryExceptionalConstant

theorem interfaceAuxiliaryFatWitnessConstant_pos : 0 < interfaceAuxiliaryFatWitnessConstant :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

end TiltedIsing.Impl.Interface
