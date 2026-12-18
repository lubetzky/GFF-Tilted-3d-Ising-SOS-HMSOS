-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionFibers
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopRepin
import Mathlib.Tactic

/-! # The original inherited child coefficient in the projected fibres -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Select the unprojected word in the resolved inherited child. -/
def secondInheritedOriginalIndex (d : ℕ) : Fin (secondRemainderTermCount d) :=
  ⟨0, by rcases d with _ | _ | d <;> simp [secondRemainderTermCount]⟩

private theorem secondInheritedOriginal_word (d : ℕ) (U : TopCanonicalPlacement d) :
    secondInheritedRemainderWord d (U, secondInheritedOriginalIndex d) =
      (topContourPlacementDatum U.1.2 U.2).1.val := by
  rcases d with _ | _ | d <;> rfl

private theorem secondInheritedOriginal_weight (a z : ℝ) (d : ℕ)
    (U : TopCanonicalPlacement d) :
    secondInheritedRemainderCoefficient a z d (U, secondInheritedOriginalIndex d) =
      rescaleEven z d * topPlacedCoefficient a U := by
  rcases d with _ | _ | d <;>
    change rescaleEven z _ * (topPlacedCoefficient a U * 1) = _ <;> rw [mul_one]

/-- The inherited original-term fibre is the signed top retained
placement fibre. The first retained point determines the parent
translation of the inherited child. -/
noncomputable def secondInheritedOriginalFiber (d : ℕ) (v : Fin (2 * (d + 1)) → Leg) :
    TopRetainedPlacement (rootedParentInput v) ≃
      {t : SecondInheritedPointFiber d v // t.val.1.2 = secondInheritedOriginalIndex d} where
  toFun U := ⟨⟨((U.val, secondInheritedOriginalIndex d), (v 0).1), by
    rw [secondInheritedOriginal_word, U.property]
    funext i
    exact Prod.ext (sub_add_cancel _ _) rfl⟩, rfl⟩
  invFun t := ⟨t.val.val.1.1, by
    have h := t.val.property
    have hi := t.property
    change t.val.val.1.2 = secondInheritedOriginalIndex d at hi
    have he : t.val.val.1 = (t.val.val.1.1, secondInheritedOriginalIndex d) := Prod.ext rfl hi
    rw [he, secondInheritedOriginal_word] at h
    let U := t.val.val.1.1
    let u := (topContourPlacementDatum U.1.2 U.2).1
    have h₀ : t.val.val.2 = (v 0).1 := by
      have hh := congrArg (fun w : Fin (2 * (d + 1)) → Leg => (w 0).1) h
      change (u.val 0).1 + t.val.val.2 = (v 0).1 at hh
      rw [u.property, zero_add] at hh
      exact hh
    apply Subtype.ext
    funext i
    have hh := congrFun h i
    change ((u.val i).1 + t.val.val.2, (u.val i).2) = v i at hh
    have hc := congrArg (fun b : Leg => b.2) hh
    have hx := congrArg (fun b : Leg => b.1) hh
    change (u.val i).1 + t.val.val.2 = (v i).1 at hx
    exact Prod.ext (eq_sub_of_add_eq (h₀ ▸ hx)) hc⟩
  left_inv _ := Subtype.ext rfl
  right_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Prod.ext rfl t.property.symm) ?_
    have h := congrArg (fun w : Fin (2 * (d + 1)) → Leg => (w 0).1) t.val.property
    have he : t.val.val.1 = (t.val.val.1.1, secondInheritedOriginalIndex d) :=
      Prod.ext rfl t.property
    rw [he, secondInheritedOriginal_word] at h
    let U := t.val.val.1.1
    let u := (topContourPlacementDatum U.1.2 U.2).1
    change (u.val 0).1 + t.val.val.2 = (v 0).1 at h
    rw [u.property, zero_add] at h
    exact h.symm

/-- Summing the original inherited placements preserves the incoming
field rescaling and gives the measured top fast kernel. -/
theorem secondInheritedOriginalFiber_hasSum :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ (z : ℝ) (d : ℕ)
      (v : Fin (2 * (d + 1)) → Leg),
        HasSum (fun t : {t : SecondInheritedPointFiber d v // t.val.1.2 = secondInheritedOriginalIndex d} =>
          secondInheritedPointCoefficient a z d v t.val)
          (rescaleEven z d * planeFastContribution 0 (planeBare a) d v) := by
  obtain ⟨r, hr, H⟩ := topRetainedPointCoefficient_hasSum
  refine ⟨r, hr, fun a ha z d v => ?_⟩
  let E := secondInheritedOriginalFiber d v
  apply E.hasSum_iff.mp
  refine ((H a ha d v).mul_left (rescaleEven z d)).congr_fun fun U => ?_
  change secondInheritedPointCoefficient a z d v (E U).val =
    rescaleEven z d * topRetainedPointCoefficient a v U
  change (∏ i, fermiPhase (secondInheritedRemainderWord d (U.val, secondInheritedOriginalIndex d) i).2
    (secondInheritedRemainderWord d (U.val, secondInheritedOriginalIndex d) i).1)⁻¹ *
    secondInheritedRemainderCoefficient a z d (U.val, secondInheritedOriginalIndex d) = _
  rw [secondInheritedOriginal_word, secondInheritedOriginal_weight, U.property]
  unfold topRetainedPointCoefficient
  ring

/-- Six-leg and higher inherited terms have only the original word.
Their collected kernel is the rescaled top fast kernel. -/
theorem secondInheritedProjectedKernel_high_eq :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ (z : ℝ) (d : ℕ)
      (v : Fin (2 * (d + 2 + 1)) → Leg),
        secondInheritedProjectedKernel a z (d + 2) v =
          rescaleEven z (d + 2) * planeFastContribution 0 (planeBare a) (d + 2) v := by
  obtain ⟨r, hr, H⟩ := secondInheritedOriginalFiber_hasSum
  refine ⟨r, hr, fun a ha z d v => ?_⟩
  let E : SecondInheritedPointFiber (d + 2) v ≃
      {t : SecondInheritedPointFiber (d + 2) v // t.val.1.2 = secondInheritedOriginalIndex (d + 2)} :=
    ⟨fun t => ⟨t, Subsingleton.elim (α := Fin 1) t.val.1.2 (secondInheritedOriginalIndex (d + 2))⟩,
      Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  exact (E.hasSum_iff.mpr (H a ha z (d + 2) v)).tsum_eq

end TiltedIsing.Impl.Reference.GMT17Printed
