-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionTranslate
import TiltedIsing.Impl.Reference.GMT17NativeKineticTranslation
import Mathlib.Tactic

/-! # Alternation of the diagonal kinetic projection after translation -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The localized two-field response with its relative placement
summed and the original colors retained in the common phase. -/
noncomputable def secondStencilChildResponse (F : (Fin 2 → Leg) → ℂ)
    (u : Fin 2 → Leg) : ℂ :=
  ∑' x : Position, (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
    ∑ j, secondStencilWeight u j * F (translateResolvedWord (secondStencilWord u j) x)

private theorem diagonalChild_phase_eq_one (u : Fin 2 → Leg)
    (h : (u 0).2 = (u 1).2) (x : Position) :
    fermiPhase (u 0).2 x * fermiPhase (u 1).2 x = 1 := by
  rw [← h, ← pow_two, fermiPhase_sq]

private theorem secondStencilWeight_swap (u : Fin 2 → Leg) (j : Fin 4) :
    secondStencilWeight (u ∘ Equiv.swap (0 : Fin 2) 1) j.succ = -secondStencilWeight u j.succ := by
  let v := u ∘ Equiv.swap (0 : Fin 2) 1
  let x := (u 1).1 - (u 0).1
  let y := (v 1).1 - (v 0).1
  have h : y = -x := by
    change (u 0).1 - (u 1).1 = -((u 1).1 - (u 0).1)
    abel
  have h₁ : (y.1 : ℂ) = -(x.1 : ℂ) := by rw [h, Prod.fst_neg, Int.cast_neg]
  have h₂ : (y.2 : ℂ) = -(x.2 : ℂ) := by rw [h, Prod.snd_neg, Int.cast_neg]
  fin_cases j
  · change (y.1 : ℂ) / 2 = -((x.1 : ℂ) / 2)
    rw [h₁, neg_div]
  · change -(y.1 : ℂ) / 2 = -(-(x.1 : ℂ) / 2)
    rw [h₁, neg_div]
  · change (y.2 : ℂ) / 2 = -((x.2 : ℂ) / 2)
    rw [h₂, neg_div]
  · change -(y.2 : ℂ) / 2 = -(-(x.2 : ℂ) / 2)
    rw [h₂, neg_div]

/-- For a diagonal bilinear the translated stencil changes sign when
the two retained input slots are exchanged. The onsite term is zero
under an alternating test and the derivative coefficients reverse
sign after reanchoring the projected child. -/
theorem secondStencilChildResponse_swap_of_diagonal (F : (Fin 2 → Leg) → ℂ)
    (hF : ∀ u, F (u ∘ Equiv.swap (0 : Fin 2) 1) = -F u) (u : Fin 2 → Leg)
    (hc : (u 0).2 = (u 1).2) :
    secondStencilChildResponse F (u ∘ Equiv.swap (0 : Fin 2) 1) =
      -secondStencilChildResponse F u := by
  let v := u ∘ Equiv.swap (0 : Fin 2) 1
  let y := (u 1).1 - (u 0).1
  let E := Equiv.addRight y
  have h₀ : v 0 = u 1 := congrArg u (Equiv.swap_apply_left _ _)
  have h₁ : v 1 = u 0 := congrArg u (Equiv.swap_apply_right _ _)
  have hvc : (v 0).2 = (v 1).2 := by rw [h₀, h₁, hc]
  have hshift (j : Fin 5) (x : Position) :
      translateResolvedWord (secondStencilWord v j) x =
        translateResolvedWord (secondStencilWord u j) (E x) := by
    funext i
    fin_cases i
    · refine Prod.ext ?_ ?_
      · change (v 0).1 + x = (u 0).1 + (x + y)
        rw [h₀]
        dsimp only [y]
        abel
      · exact (congrArg Prod.snd h₀).trans hc.symm
    · refine Prod.ext ?_ ?_
      · change ((v 0).1 + secondStencilOffset j) + x =
          ((u 0).1 + secondStencilOffset j) + (x + y)
        rw [h₀]
        dsimp only [y]
        abel
      · exact (congrArg Prod.snd h₁).trans hc
  have hzero (x : Position) : F (translateResolvedWord (secondStencilWord u 0) x) = 0 := by
    let A := translateResolvedWord (secondStencilWord u 0) x
    have hh : A 0 = A 1 := by
      refine Prod.ext ?_ hc
      change (u 0).1 + x = ((u 0).1 + secondStencilOffset 0) + x
      simp [secondStencilOffset]
    have he : A ∘ Equiv.swap (0 : Fin 2) 1 = A := by
      funext i
      fin_cases i
      · exact hh.symm
      · exact hh
    have hA := hF A
    rw [he] at hA
    exact add_self_eq_zero.mp (by linear_combination hA)
  let f (u : Fin 2 → Leg) (x : Position) :=
    ∑ j, secondStencilWeight u j * F (translateResolvedWord (secondStencilWord u j) x)
  have hsplit (a : Fin 2 → Leg) (x : Position) : f a x =
      secondStencilWeight a 0 * F (translateResolvedWord (secondStencilWord a 0) x) +
      ∑ j : Fin 4, secondStencilWeight a j.succ * F (translateResolvedWord (secondStencilWord a j.succ) x) :=
    Fin.sum_univ_succ _
  have hf (x : Position) : f v x = -f u (E x) := by
    rw [hsplit v x, hsplit u (E x)]
    simp only [hshift, hzero, mul_zero, zero_add, v, secondStencilWeight_swap, neg_mul,
      Finset.sum_neg_distrib]
  change secondStencilChildResponse F v = _
  unfold secondStencilChildResponse
  simp only [diagonalChild_phase_eq_one _ hvc, diagonalChild_phase_eq_one _ hc, one_mul]
  change (∑' x, f v x) = -(∑' x, f u x)
  simp only [hf, tsum_neg]
  exact congrArg Neg.neg (E.tsum_eq (f u))

end TiltedIsing.Impl.Reference.GMT17Printed
