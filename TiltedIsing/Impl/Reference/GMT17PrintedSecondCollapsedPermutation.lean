-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionTranslate
import TiltedIsing.Impl.Reference.GMT17NativeBareReadout
import Mathlib.Tactic

/-! # Alternation of a collapsed child after its relative translation -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The response to a collapsed quartic in a parent, with the other
children fixed and this child's relative translation summed. -/
noncomputable def secondCollapsedChildResponse (F : (Fin 4 → Leg) → ℂ)
    (u : Fin 4 → Leg) : ℂ :=
  ∑' x : Position, (∏ i, fermiPhase (u i).2 x) *
    F (translateResolvedWord (secondCollapsedWord u) x)

private theorem alternatingFourLegTest_zero_of_eq (F : (Fin 4 → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin 4)), F (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F u)
    (u : Fin 4 → Leg) (i j : Fin 4) (hij : i ≠ j) (he : u i = u j) : F u = 0 := by
  have hu : u ∘ Equiv.swap i j = u := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [he]
    by_cases hkj : k = j
    · subst k
      simp [he]
    exact congrArg u (Equiv.swap_apply_of_ne_of_ne hki hkj)
  have h := hF u (Equiv.swap i j)
  rw [hu, Equiv.Perm.sign_swap hij] at h
  push_cast at h
  exact add_self_eq_zero.mp (by linear_combination h)

private theorem secondCollapsedChildResponse_eq_zero_of_repeated_color
    (F : (Fin 4 → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin 4)), F (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F u)
    (u : Fin 4 → Leg) (h : ¬ Function.Injective (fun i => (u i).2)) :
    secondCollapsedChildResponse F u = 0 := by
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp h
  unfold secondCollapsedChildResponse
  rw [show (fun x : Position => (∏ i, fermiPhase (u i).2 x) *
      F (translateResolvedWord (secondCollapsedWord u) x)) = fun _ => 0 from funext fun x => by
    let v := translateResolvedWord (secondCollapsedWord u) x
    have hv : v i = v j := Prod.ext rfl he
    have hz := alternatingFourLegTest_zero_of_eq F hF v i j hij hv
    change (∏ i, fermiPhase (u i).2 x) * F v = 0
    rw [hz, mul_zero]]
  exact tsum_zero

private theorem fermiPhase_prod_of_injective_colors (u : Fin 4 → Leg)
    (hu : Function.Injective (fun i => (u i).2)) (x : Position) :
    (∏ i, fermiPhase (u i).2 x) = 1 := by
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective _ hu.bijective_of_finite
  exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).trans (fermiPhase_product x)

/-- Quartic collapse restores input-slot alternation after summing the
relative translation. For distinct colors the common phase is one and
the change of anchor is a translation of the summation variable. For
repeated colors the complete alternating parent response vanishes. -/
theorem secondCollapsedChildResponse_permute (F : (Fin 4 → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin 4)), F (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F u)
    (u : Fin 4 → Leg) (σ : Equiv.Perm (Fin 4)) :
    secondCollapsedChildResponse F (u ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * secondCollapsedChildResponse F u := by
  by_cases hu : Function.Injective (fun i => (u i).2)
  · have hσ : Function.Injective (fun i => ((u ∘ σ) i).2) := hu.comp σ.injective
    let y := (u (σ 0)).1 - (u 0).1
    let E := Equiv.addRight y
    have hshift (x : Position) :
        translateResolvedWord (secondCollapsedWord (u ∘ σ)) x =
          translateResolvedWord (secondCollapsedWord u) (E x) ∘ σ := by
      funext i
      refine Prod.ext ?_ rfl
      change (u (σ 0)).1 + x = (u 0).1 + (x + ((u (σ 0)).1 - (u 0).1))
      abel
    unfold secondCollapsedChildResponse
    simp only [fermiPhase_prod_of_injective_colors _ hu, fermiPhase_prod_of_injective_colors _ hσ,
      one_mul, hshift, hF, tsum_mul_left]
    exact congrArg (_ * ·) (E.tsum_eq (fun x => F (translateResolvedWord (secondCollapsedWord u) x)))
  · have hσ : ¬ Function.Injective (fun i => ((u ∘ σ) i).2) := by
      intro h
      apply hu
      intro i j he
      obtain ⟨k, rfl⟩ := σ.surjective i
      obtain ⟨l, rfl⟩ := σ.surjective j
      exact congrArg σ (h he)
    rw [secondCollapsedChildResponse_eq_zero_of_repeated_color F hF _ hσ,
      secondCollapsedChildResponse_eq_zero_of_repeated_color F hF _ hu, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
