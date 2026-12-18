-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum

/-! # The ordinary presentation cap at smaller spatial exponents -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The restored-word ordinary cap is monotone in the spatial
exponent. The same signed presentations are admissible at both
exponents. -/
theorem stagedOrdinaryNuExt_mono_spatial
    (w : Window) (H : ℝ) {κ κ' : ℝ} (hκ : κ ≤ κ') (j : ℕ) (a : PreparedCoords w) :
    stagedOrdinaryNuExt w H κ j a ≤ stagedOrdinaryNuExt w H κ' j a := by
  letI : Fact (0 < stagedScale j * (packet7InitialRadius w.D / 2 * w.L)) :=
    ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
  apply le_iInf
  intro l
  apply le_iInf
  intro hl
  refine (stagedOrdinaryNuExt_le w H κ j l hl).trans ?_
  clear hl
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons]
    refine add_le_add (mul_le_mul' le_rfl ?_) ih
    unfold stagedOrdinaryMass stagedAnchoredVariation
    have ht := t.two_le
    have : Nonempty (Fin t.f ⊕ Fin 0) := ⟨.inl ⟨0,(by omega : 0 < t.f)⟩⟩
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      referenceTorus_torusSteinerWeight_mono _ hκ (stagedScale j • x))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
