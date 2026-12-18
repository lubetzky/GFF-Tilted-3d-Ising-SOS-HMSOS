-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondActualMixedParent
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCollectedDiagonal
import Mathlib.Tactic

/-! # Replacing all quadratic child rows of a branching second-shell parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem RootedTopWord.eq_diagonal_of_not_mixed (v : RootedTopWord 0)
    (h : ¬ MixedQuadraticChild ⟨0, v⟩) :
    v.val = ![(0, (v.val 0).2), ((v.val 1).1, (v.val 0).2)] := by
  have hγ : (v.val 0).2 = (v.val 1).2 := by
    by_contra hn
    exact h ⟨rfl, hn⟩
  funext i
  fin_cases i
  · exact Prod.ext v.property rfl
  · exact Prod.ext rfl hγ.symm

private theorem tsum_eq_of_zero_on_subset {ι : Type} (s : Set ι) {f g : ι → ℂ}
    (hf : Summable f) (hg : Summable g)
    (hf₀ : HasSum (fun i : s => f i.val) 0)
    (hg₀ : HasSum (fun i : s => g i.val) 0)
    (h : ∀ i : (sᶜ : Set ι), f i.val = g i.val) :
    (∑' i, f i) = ∑' i, g i := by
  have h₁ := hf.tsum_subtype_add_tsum_subtype_compl s
  have h₂ := hg.tsum_subtype_add_tsum_subtype_compl s
  rw [hf₀.tsum_eq, zero_add] at h₁
  rw [hg₀.tsum_eq, zero_add] at h₂
  exact h₁.symm.trans ((tsum_congr h).trans h₂)

/-- Under the joint relative placement sum, replacing every degree-two
resolved child by the native prepared quadratic preserves the full
branching order. Same-colour coefficients are identified with the
kinetic stencil and each mixed-colour slice sums to zero under the
common signed parent majorant. -/
theorem secondResolvedBranchingOrder_eq_quadraticPrepared :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 → (z : ℂ) = planeRatio (secondIncomingPoint a) →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ),
        let R := secondCompleteProjectedKernel a w z
        let P : PlaneKernel := fun m v =>
          if m = 0 then planePrepared (secondIncomingPoint a) m v else R m v
        (∑' A, secondMixedRelativeTest (fun _ : Fin (n + 2) => R) z q A) =
          ∑' A, secondMixedRelativeTest (fun _ : Fin (n + 2) => P) z q A := by
  classical
  obtain ⟨r₁, hr₁, H₁⟩ := secondMixedRelativeTest_actual_summable_and_mixedChild_zero
  obtain ⟨r₂, hr₂, H₂⟩ := secondCompleteProjectedKernel_diagonal_eq_prepared
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro a w ha hw z hz hZ d hd q n R P
  let choice (S : Finset (Fin (n + 2))) (i : Fin (n + 2)) (m : ℕ) : Bool :=
    decide (i ∈ S ∧ m = 0)
  let K (S : Finset (Fin (n + 2))) (i : Fin (n + 2)) : PlaneKernel :=
    fun m v => if choice S i m then planePrepared (secondIncomingPoint a) m v else R m v
  let F (S : Finset (Fin (n + 2))) := secondMixedRelativeTest (K S) z q
  have hf (S : Finset (Fin (n + 2))) := H₁ a w (ha.trans (min_le_left _ _))
    (hw.trans (min_le_left _ _)) z hz d hd q n (choice S)
  have hrows (v : RootedTopWord 0) (hv : ¬ MixedQuadraticChild ⟨0, v⟩) :
      R 0 v.val = planePrepared (secondIncomingPoint a) 0 v.val := by
    rw [v.eq_diagonal_of_not_mixed hv]
    exact H₂ a (ha.trans (min_le_right _ _)) w z hz hZ _ _
  have hchange (S : Finset (Fin (n + 2))) (r : Fin (n + 2)) :
      (∑' A, F (insert r S) A) = ∑' A, F S A := by
    let T : Set (SecondParentRelativeDatum (n + 1) d) := {A | MixedQuadraticChild (A.1 r)}
    refine tsum_eq_of_zero_on_subset T (hf (insert r S)).1 (hf S).1
      ((hf (insert r S)).2 r) ((hf S).2 r) ?_
    intro A
    have hA : ¬ MixedQuadraticChild (A.val.1 r) := A.property
    unfold F secondMixedRelativeTest
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = r
    · subst i
      have he (V : SecondChildShape) (hV : ¬ MixedQuadraticChild V) :
          K (insert r S) r V.1 V.2.val = K S r V.1 V.2.val := by
        obtain ⟨m, v⟩ := V
        change K (insert r S) r m v.val = K S r m v.val
        by_cases hm : m = 0
        · subst m
          simp only [K, choice, decide_eq_true_eq, Finset.mem_insert_self, true_and, ite_true]
          split
          · rfl
          · exact (hrows v hV).symm
        · simp only [K, choice, decide_eq_true_eq, hm, and_false, ite_false]
      exact he (A.val.1 r) hA
    · simp only [K, choice, Finset.mem_insert, hi, false_or]
  have hS (S : Finset (Fin (n + 2))) : (∑' A, F S A) = ∑' A, F ∅ A := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert r S _ ih => exact (hchange S r).trans ih
  have h₀ : K ∅ = fun _ => R := by
    funext i m v
    simp only [K, choice, Finset.notMem_empty, false_and, decide_false, Bool.false_eq_true, ite_false]
  have h₁ : K Finset.univ = fun _ => P := by
    funext i m v
    simp only [K, choice, Finset.mem_univ, true_and, decide_eq_true_eq, P]
  have h := (hS Finset.univ).symm
  simpa only [F, h₀, h₁] using h

end TiltedIsing.Impl.Reference.GMT17Printed
