-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCarryCollapse
import Mathlib.Tactic

/-! # Alternating the collapsed colors inside the full signed parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem preparedParentChildResponse_permute {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hC : ∀ x y, C x y = -C y x)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : Fin (2 * (d + 1)) → Momentum)
    (i : Fin (s + 1)) (F : PlaneSlot degree → PlaneField)
    (V : Fin (2 * (degree i + 1)) → PlaneField)
    (σ : Equiv.Perm (Fin (2 * (degree i + 1)))) :
    secondParentChildResponse C c p i F (V ∘ σ) =
      ((σ.sign : ℤ) : ℂ) * secondParentChildResponse C c p i F V := by
  classical
  let σs : ∀ j : Fin (s + 1), Equiv.Perm (Fin (2 * (degree j + 1))) :=
    Function.update (fun _ => 1) i σ
  let F' (b : PlaneSlot degree) :=
    if h : b.1 = i then V (h ▸ b.2) else F b
  have he : (fun b : PlaneSlot degree =>
      if h : b.1 = i then (V ∘ σ) (h ▸ b.2) else F b) =
      F' ∘ Equiv.sigmaCongrRight σs := by
    funext b
    rcases b with ⟨j, a⟩
    by_cases h : j = i
    · subst j
      simp [F', σs]
      change V (σ a) = V (σs i a)
      simp [σs]
    · simp [F', σs, h]
  have hs : (∏ j, (((σs j).sign : ℤ) : ℂ)) = ((σ.sign : ℤ) : ℂ) := by
    rw [Finset.prod_eq_single i]
    · simp [σs]
    · intro j _ hj
      simp [σs, Function.update_of_ne hj]
    · simp
  rw [secondParentChildResponse_apply, secondParentChildResponse_apply, he]
  change secondParentMultilinear C c p (F' ∘ Equiv.sigmaCongrRight σs) =
    ((σ.sign : ℤ) : ℂ) * secondParentMultilinear C c p F'
  simpa only [hs] using secondParentMultilinear_permute C hC F' σs c p

/-- The parent response to one prepared child is alternating after the
complete signed selection sum. All other slots and the pairing stay fixed. -/
noncomputable def preparedParentAlternatingResponse {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hC : ∀ x y, C x y = -C y x)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : Fin (2 * (d + 1)) → Momentum)
    (i : Fin (s + 1)) (F : PlaneSlot degree → PlaneField) :
    PlaneField [⋀^Fin (2 * (degree i + 1))]→ₗ[ℂ] ℂ where
  toMultilinearMap := secondParentChildResponse C c p i F
  map_eq_zero_of_eq' := by
    intro V a b hab hne
    have hswap : V ∘ Equiv.swap a b = V := by
      funext k
      by_cases ha : k = a
      · subst k
        simpa using hab.symm
      by_cases hb : k = b
      · subst k
        simpa using hab
      exact congrArg V (Equiv.swap_apply_of_ne_of_ne ha hb)
    have h := preparedParentChildResponse_permute C hC c p i F V (Equiv.swap a b)
    rw [hswap, Equiv.Perm.sign_swap hne] at h
    push_cast at h
    linear_combination h / 2

/-- Order the collapsed colors only after assembling the signed parent
response. In particular the inherited weight is the normalized collapsed
coefficient of the given word, including its color permutation sign. -/
theorem preparedParentInheritedQuartic_mark_ordered {s d : ℕ}
    {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hC : ∀ x y, C x y = -C y x)
    (c : Fin (2 * (d + 1)) → Fin 4) (p : Fin (2 * (d + 1)) → Momentum)
    (i : Fin (s + 1)) (hi : degree i = 1) (F : PlaneSlot degree → PlaneField)
    (z : ℝ) (M : PlaneGroupedMonomial 1) :
    let R : PlaneField [⋀^Fin 4]→ₗ[ℂ] ℂ :=
      cast (congrArg (fun n : ℕ => PlaneField [⋀^Fin (2 * (n + 1))]→ₗ[ℂ] ℂ) hi)
        (preparedParentAlternatingResponse C hC c p i F)
    (prepareWord z ⟨1, M⟩).response 1 R =
      ∑ v ∈ Fintype.piFinset (fun k => (M.field k).support),
        (preparedParentResolvedQuarticWeight z M v * R (fun k => planeFieldAt (v k)) -
          preparedParentCollapsedQuarticWeight z M v * R (fun k => planeFieldAt ((v 0).1, k))) := by
  intro R
  exact preparedParentInheritedQuartic_response_ordered z M R

end TiltedIsing.Impl.Reference.GMT17Printed
