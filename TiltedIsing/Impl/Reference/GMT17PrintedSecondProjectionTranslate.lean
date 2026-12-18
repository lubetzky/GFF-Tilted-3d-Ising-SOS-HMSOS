-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionBudget
import Mathlib.Tactic

/-! # Reanchoring the projected fields without moving the bare phases -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Resolving a remainder changes positions but keeps each Majorana
color in its original ordered slot. -/
theorem secondRemainderTermWord_color (d : ℕ) (u : Fin (2 * (d + 1)) → Leg)
    (t : Fin (secondRemainderTermCount d)) (i : Fin (2 * (d + 1))) :
    (secondRemainderTermWord d u t i).2 = (u i).2 := by
  rcases d with _ | _ | d
  · refine Fin.cases rfl (fun j => ?_) t
    fin_cases i <;> rfl
  · exact Fin.cases rfl (fun _ => rfl) t
  · rfl

/-- The anchored symmetric kinetic stencil and the quartic collapse
commute with a common spatial translation of their ordered input. -/
theorem secondRemainderTermWord_translate (d : ℕ) (u : Fin (2 * (d + 1)) → Leg)
    (t : Fin (secondRemainderTermCount d)) (x : Position) :
    secondRemainderTermWord d (translateResolvedWord u x) t =
      translateResolvedWord (secondRemainderTermWord d u t) x := by
  rcases d with _ | _ | d
  · refine Fin.cases rfl (fun j => ?_) t
    funext i
    fin_cases i
    · rfl
    · refine Prod.ext ?_ rfl
      change (u 0).1 + x + secondStencilOffset j = (u 0).1 + secondStencilOffset j + x
      abel
  · exact Fin.cases rfl (fun _ => rfl) t
  · rfl

/-- The lattice differences in the signed quadratic jet depend on the
displacement of the child fields and are unchanged when repinning them. -/
theorem secondStencilWeight_translate (u : Fin 2 → Leg) (j : Fin 5) (x : Position) :
    secondStencilWeight (translateResolvedWord u x) j = secondStencilWeight u j := by
  have h : ((translateResolvedWord u x) 1).1 - ((translateResolvedWord u x) 0).1 =
      (u 1).1 - (u 0).1 := add_sub_add_right_eq_sub _ _ _
  simp only [secondStencilWeight, h]

/-- The phase gained by translating any resolved word is the phase of
the same translation on the original word. Thus the projected parent
keeps the original phase in each signed child coefficient. -/
theorem secondRemainderTerm_translationPhase (d : ℕ) (u : Fin (2 * (d + 1)) → Leg)
    (t : Fin (secondRemainderTermCount d)) (x : Position) :
    (∏ i, fermiPhase (secondRemainderTermWord d u t i).2 x) =
      ∏ i, fermiPhase (u i).2 x := by
  simp only [secondRemainderTermWord_color]

end TiltedIsing.Impl.Reference.GMT17Printed
