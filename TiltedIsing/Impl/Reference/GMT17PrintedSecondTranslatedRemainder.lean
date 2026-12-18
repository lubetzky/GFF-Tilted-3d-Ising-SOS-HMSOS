-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCollapsedPermutation
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondDiagonalStencilPermutation
import Mathlib.Tactic

/-! # Alternation after summing a prepared child's translation -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The phase-restored point response at one translation of a child. -/
noncomputable def translatedChildTerm {n : ℕ} (F : (Fin n → Leg) → ℂ)
    (u : Fin n → Leg) (x : Position) : ℂ :=
  (∏ i, fermiPhase (u i).2 x) * F (translateResolvedWord u x)

/-- The resolved response to one child, after summing the child's translation.
The other child fields and the complete signed parent response are held fixed. -/
noncomputable def secondTranslatedRemainderResponse (d : ℕ)
    (F : (Fin (2 * (d + 1)) → Leg) → ℂ) (u : Fin (2 * (d + 1)) → Leg) : ℂ :=
  ∑ j : Fin (secondRemainderTermCount d), secondRemainderTermWeight d u j *
    ∑' x, translatedChildTerm F (secondRemainderTermWord d u j) x

private theorem translatedChildTerm_permute {n : ℕ} (F : (Fin n → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin n)), F (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F u)
    (u : Fin n → Leg) (σ : Equiv.Perm (Fin n)) (x : Position) :
    translatedChildTerm F (u ∘ σ) x = ((Equiv.Perm.sign σ : ℤ) : ℂ) * translatedChildTerm F u x := by
  unfold translatedChildTerm
  have hp : (∏ i, fermiPhase ((u ∘ σ) i).2 x) = ∏ i, fermiPhase (u i).2 x :=
    Fintype.prod_equiv σ _ _ fun _ => rfl
  rw [hp, show translateResolvedWord (u ∘ σ) x = translateResolvedWord u x ∘ σ from rfl, hF]
  ring

private theorem translatedChildResponse_permute {n : ℕ} (F : (Fin n → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin n)), F (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F u)
    (u : Fin n → Leg) (σ : Equiv.Perm (Fin n)) :
    (∑' x, translatedChildTerm F (u ∘ σ) x) = ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑' x, translatedChildTerm F u x := by
  simp only [translatedChildTerm_permute F hF, tsum_mul_left]

private theorem secondTranslatedQuarticRemainderResponse_eq
    (F : (Fin 4 → Leg) → ℂ) (u : Fin 4 → Leg) :
    secondTranslatedRemainderResponse 1 F u =
      (∑' x, translatedChildTerm F u x) - secondCollapsedChildResponse F u := by
  unfold secondTranslatedRemainderResponse
  change (∑ j : Fin 2, secondRemainderTermWeight 1 u j *
    ∑' x, translatedChildTerm F (secondRemainderTermWord 1 u j) x) = _
  rw [Fin.sum_univ_two]
  change 1 * (∑' x, translatedChildTerm F u x) +
    (-1) * (∑' x, translatedChildTerm F (secondCollapsedWord u) x) = _
  have h (x : Position) : translatedChildTerm F (secondCollapsedWord u) x =
      (∏ i, fermiPhase (u i).2 x) * F (translateResolvedWord (secondCollapsedWord u) x) := rfl
  simp only [h, one_mul, neg_one_mul, secondCollapsedChildResponse, sub_eq_add_neg]

/-- The quartic subtraction is alternating after summing the child
translation. Changing the first retained slot is therefore valid in
the integrated signed response. -/
theorem secondTranslatedQuarticRemainderResponse_permute (F : (Fin 4 → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin 4)), F (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F u)
    (u : Fin 4 → Leg) (σ : Equiv.Perm (Fin 4)) :
    secondTranslatedRemainderResponse 1 F (u ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * secondTranslatedRemainderResponse 1 F u := by
  rw [secondTranslatedQuarticRemainderResponse_eq, secondTranslatedQuarticRemainderResponse_eq,
    translatedChildResponse_permute F hF, secondCollapsedChildResponse_permute F hF, mul_sub]

private theorem secondTranslatedQuadraticRemainderResponse_eq_of_summable
    (F : (Fin 2 → Leg) → ℂ) (u : Fin 2 → Leg)
    (hS : ∀ j : Fin 5, Summable (translatedChildTerm F (secondStencilWord u j))) :
    secondTranslatedRemainderResponse 0 F u =
      (∑' x, translatedChildTerm F u x) - secondStencilChildResponse F u := by
  unfold secondTranslatedRemainderResponse
  change (∑ j : Fin (5 + 1), secondRemainderTermWeight 0 u j *
    ∑' x, translatedChildTerm F (secondRemainderTermWord 0 u j) x) = _
  rw [Fin.sum_univ_succ]
  change 1 * (∑' x, translatedChildTerm F u x) +
    (∑ j : Fin 5, -secondStencilWeight u j * ∑' x, translatedChildTerm F (secondStencilWord u j) x) = _
  have hterm (j : Fin 5) (x : Position) : translatedChildTerm F (secondStencilWord u j) x =
      (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) * F (translateResolvedWord (secondStencilWord u j) x) := by
    rw [translatedChildTerm, Fin.prod_univ_two]
    rfl
  have hS₁ (j : Fin 5) : Summable (fun x => secondStencilWeight u j *
      translatedChildTerm F (secondStencilWord u j) x) := (hS j).mul_left _
  have hs :
      (∑' x, ∑ j : Fin 5, secondStencilWeight u j * translatedChildTerm F (secondStencilWord u j) x) =
        ∑ j : Fin 5, secondStencilWeight u j * ∑' x, translatedChildTerm F (secondStencilWord u j) x := by
    rw [Summable.tsum_finsetSum (fun j _ => hS₁ j)]
    simp only [tsum_mul_left]
  have hStencil : secondStencilChildResponse F u =
      ∑ j : Fin 5, secondStencilWeight u j * ∑' x, translatedChildTerm F (secondStencilWord u j) x := by
    rw [← hs]
    unfold secondStencilChildResponse
    apply tsum_congr
    intro x
    simp only [hterm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [hStencil, one_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The diagonal kinetic subtraction is alternating after summing the
child translation. The summability hypotheses concern the signed
parent response to the five stencil terms. -/
theorem secondTranslatedQuadraticRemainderResponse_swap_of_diagonal_of_summable
    (F : (Fin 2 → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin 2)), F (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F u)
    (u : Fin 2 → Leg) (hc : (u 0).2 = (u 1).2)
    (hS : ∀ j : Fin 5, Summable (translatedChildTerm F (secondStencilWord u j)))
    (hS' : ∀ j : Fin 5,
      Summable (translatedChildTerm F (secondStencilWord (u ∘ Equiv.swap (0 : Fin 2) 1) j))) :
    secondTranslatedRemainderResponse 0 F (u ∘ Equiv.swap (0 : Fin 2) 1) =
      -secondTranslatedRemainderResponse 0 F u := by
  let σ := Equiv.swap (0 : Fin 2) 1
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) = -1 := by
    simp [σ]
  have hF' (v : Fin 2 → Leg) : F (v ∘ σ) = -F v := by rw [hF, hsign, neg_one_mul]
  rw [secondTranslatedQuadraticRemainderResponse_eq_of_summable F _ hS',
    secondTranslatedQuadraticRemainderResponse_eq_of_summable F _ hS,
    translatedChildResponse_permute F hF,
    secondStencilChildResponse_swap_of_diagonal F hF' u hc]
  change (((Equiv.Perm.sign σ : ℤ) : ℂ) * _) - _ = _
  rw [hsign, neg_one_mul]
  ring

/-- A mixed quadratic remainder vanishes after summing the parent
translation if the signed response vanishes for each mixed point word.
The same condition applies to the original word and the stencil words
because the remainder preserves the colour at every slot. -/
theorem secondTranslatedQuadraticRemainderResponse_eq_zero_of_mixed
    (F : (Fin 2 → Leg) → ℂ)
    (hMixed : ∀ v, (v 0).2 ≠ (v 1).2 → HasSum (translatedChildTerm F v) 0)
    (u : Fin 2 → Leg) (hu : (u 0).2 ≠ (u 1).2) :
    secondTranslatedRemainderResponse 0 F u = 0 := by
  unfold secondTranslatedRemainderResponse
  refine Finset.sum_eq_zero fun j _ => ?_
  let v := secondRemainderTermWord 0 u j
  have hv : (v 0).2 ≠ (v 1).2 := by
    simpa only [v, secondRemainderTermWord_color] using hu
  rw [(hMixed v hv).tsum_eq, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
