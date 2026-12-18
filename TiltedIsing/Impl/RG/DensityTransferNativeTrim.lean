-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
public import TiltedIsing.Impl.Reference.PositionTorusTrimReadout
import Mathlib.Tactic

/-! # Native one-source Taylor trim at the moving character -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- At a conserving coordinate the actual native one-source Taylor
branches reproduce the moving word up to its signed contact. Marked
outputs are already in their receiving field units. -/
theorem nativeTransferWord_trim_coord
    (w : Window) {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 1 dirs)
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ)
    [Fact (0 < r*(packet7InitialRadius w.D / 2*w.L))]
    [Fact (0 < (r/2)*(packet7InitialRadius w.D / 2*w.L))]
    (β : Fin f → Bool × Bool) (q : Fin 1 → ℤ × ℤ)
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let geom := nativePositionTrimGeometryT T r hr
    let read := (basis _).coord u
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤ →
    (∑ b, read (finiteWindowTransferWord w β (trim.directions b) q (trim.measure geom U b))) =
      read (finiteWindowTransferWord w β dirs q U) - trim.contactReadT c w.L T r hr a β read U := by
  intro c T a geom read hNeutral hMass
  cases trim with
  | keep h =>
    change (∑ _ : Unit, read (finiteWindowTransferWord w β dirs q U)) = _ - 0
    rw [Fintype.sum_unique, sub_zero]
  | marked hf hm hd =>
    have hNil : dirs = fun _ => [] := by
      funext l
      have h : (dirs l).length ≤ ordinaryJetOrder dirs :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (dirs i).length) (Finset.mem_univ l)
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hd ▸ h))
    subst dirs
    exact finiteWindowTransferWord_markedFirstTrim_coord w r κ hr hκ β q U u hNeutral hMass
  | quadratic hf hm hd => omega
  | slope hf hm hd => omega
  | quartic hf hm hd => omega

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
