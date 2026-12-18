-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionBudget
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondRemainderContraction
import Mathlib.Tactic

/-! # Signed response of a parent to the resolved projections -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- At fixed other parent fields and fixed ordered external selection,
resolving the quadratic remainder into point words preserves the complete
signed response. The response may attach the differentiated slot to a
fast line or to an outgoing field. -/
theorem secondQuadraticRemainder_response_eq_resolved
    (F : MultilinearMap ℂ (fun _ : Fin 2 => PlaneField) ℂ) (w : Fin 2 → Leg) :
    F (quadraticRemainderWord w) =
      ∑ j : Fin (secondRemainderTermCount 0),
        secondRemainderTermWeight 0 w j *
          F (fun i => planeFieldAt (secondRemainderTermWord 0 w j i)) := by
  let U := fun i => planeFieldAt (w i)
  let L := F.toLinearMap U 1
  have hL (V : PlaneField) : L V = F ![planeFieldAt (w 0), V] := by
    change F (Function.update U 1 V) = _
    congr 1
    funext i
    fin_cases i <;> simp [U]
  have hJet : (∑ j, secondStencilWeight w j * L (planeFieldAt (secondStencilWord w j 1))) =
      L (planeFieldJet (w 0).1 (w 1).1 (w 1).2) := by
    rw [← secondStencil_sum_field_eq w, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hU : F U = L (planeFieldAt (w 1)) := by
    change _ = F (Function.update U 1 (U 1))
    rw [Function.update_eq_self]
  have hv (i : Fin 5) : F (fun k => planeFieldAt (secondStencilWord w i k)) =
      F ![planeFieldAt (w 0), planeFieldAt (secondStencilWord w i 1)] := by
    congr 1
    funext k
    fin_cases k <;> rfl
  change _ = ∑ j : Fin (5 + 1), secondRemainderTermWeight 0 w j *
    F (fun i => planeFieldAt (secondRemainderTermWord 0 w j i))
  rw [Fin.sum_univ_succ]
  change _ = 1 * F U + ∑ i : Fin 5,
    -secondStencilWeight w i * F (fun k => planeFieldAt (secondStencilWord w i k))
  simp only [one_mul, neg_mul, Finset.sum_neg_distrib, hv, ← hL, hJet, ← sub_eq_add_neg, hU]
  rw [← map_sub]
  exact (hL _).symm

/-- Resolving the prepared quartic before a signed parent response gives
the original term and the negative collapsed onsite term, by the exact
three-term telescope in (6.55). -/
theorem secondQuarticRemainder_response_eq_resolved
    (F : MultilinearMap ℂ (fun _ : Fin 4 => PlaneField) ℂ) (w : Fin 4 → Leg) :
    (∑ i, F (quarticRemainderWords w i)) =
      ∑ j : Fin (secondRemainderTermCount 1),
        secondRemainderTermWeight 1 w j *
          F (fun i => planeFieldAt (secondRemainderTermWord 1 w j i)) := by
  classical
  have hdiff (i : Fin 4) (A B C : Fin 4 → PlaneField)
      (hi : A i = B i - C i) (hs : ∀ k, k ≠ i → A k = B k ∧ A k = C k) :
      F A = F B - F C := by
    let L := F.toLinearMap A i
    have hA : L (A i) = F A := by
      change F (Function.update A i (A i)) = _
      rw [Function.update_eq_self]
    have hB : L (B i) = F B := by
      change F (Function.update A i (B i)) = _
      congr 1
      funext j
      by_cases h : j = i
      · subst j; simp
      · rw [Function.update_of_ne h, (hs j h).1]
    have hC : L (C i) = F C := by
      change F (Function.update A i (C i)) = _
      congr 1
      funext j
      by_cases h : j = i
      · subst j; simp
      · rw [Function.update_of_ne h, (hs j h).2]
    rw [← hA, ← hB, ← hC, hi, map_sub]
  change _ = ∑ j : Fin 2, secondRemainderTermWeight 1 w j *
    F (fun i => planeFieldAt (secondRemainderTermWord 1 w j i))
  rw [quarticRemainder_telescope_of_slotDifference F hdiff, Fin.sum_univ_two]
  change _ = 1 * F (fun i => planeFieldAt (w i)) +
    (-1 : ℂ) * F (fun i => planeFieldAt (secondCollapsedWord w i))
  simp only [secondCollapsedWord, one_mul, neg_one_mul, sub_eq_add_neg]

end TiltedIsing.Impl.Reference.GMT17Printed
