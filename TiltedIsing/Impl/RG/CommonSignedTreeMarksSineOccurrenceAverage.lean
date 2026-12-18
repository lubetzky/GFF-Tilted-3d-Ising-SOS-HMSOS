-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksWickOccurrence

import Mathlib.Tactic

/-! # Signed sine displacement sums with one fixed covariance occurrence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- Independent finite differences act on the chosen covariance mark
before its modulus. The direction is tied to the two ordered occurrence
slots, even when other slots have identical physical legs and sites. -/
theorem wickHistoryMarkedOccurrence_sum_endpoints {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    {A B : Type*} [Fintype A] [Fintype B] (c : Fin q → A → ℂ) (w : Fin q → B → ℂ)
    (g dg : Fin q → Fin q → A → B → ℂ) :
    let C (G : Fin q → Fin q → A → B → ℂ) (u : Fin q → A) (v : Fin q → B) :
        Matrix (Fin q) (Fin q) ℂ := fun i j => G i j (u i) (v j)
    let E (G : Fin q → Fin q → A → B → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ x, ∑ y, c i x * w j y * G i j x y
    (∑ u : Fin q → A, ∑ v : Fin q → B, ((∏ i, c i (u i)) * (∏ j, w j (v j))) *
      wickHistoryMarkedOccurrence d h (C g u v) (C dg u v) o) =
        wickHistoryMarkedOccurrence d h (E g) (E dg) o := by
  classical
  intro C E
  let P i j : Prop := (i, j) = wickMarkPair h.2.val o
  let G (θ : ℝ) i j x y := g i j x y + (θ : ℂ) * if P i j then dg i j x y else 0
  let W (u : Fin q → A) (v : Fin q → B) := (∏ i, c i (u i)) * (∏ j, w j (v j))
  let restrict (X : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ :=
    fun i j => if P i j then X i j else 0
  have hC (θ : ℝ) (u : Fin q → A) (v : Fin q → B) :
      C (G θ) u v = C g u v + (θ : ℂ) • restrict (C dg u v) := rfl
  have hE (θ : ℝ) : E (G θ) = E g + (θ : ℂ) • restrict (E dg) := by
    ext i j
    change (∑ x, ∑ y, c i x * w j y * (g i j x y + (θ : ℂ) * (if P i j then dg i j x y else 0))) =
      (∑ x, ∑ y, c i x * w j y * g i j x y) +
        (θ : ℂ) * (if P i j then ∑ x, ∑ y, c i x * w j y * dg i j x y else 0)
    by_cases hij : P i j
    · simp only [hij, ite_true, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    · simp only [hij, ite_false, mul_zero, add_zero]
  have hsum (θ : ℝ) :
      (∑ u, ∑ v, W u v * renormalizedVertexBBFChannel d (C (G θ) u v) h.1.val h.2.val) =
        renormalizedVertexBBFChannel d (E (G θ)) h.1.val h.2.val :=
    wickHistory_sum_channel d h c w (G θ)
  have hdiff : HasDerivAt
      (fun θ : ℝ => ∑ u, ∑ v,
        W u v * renormalizedVertexBBFChannel d (C (G θ) u v) h.1.val h.2.val)
      (∑ u, ∑ v, W u v * wickHistoryMarkedOccurrence d h (C g u v) (C dg u v) o) 0 := by
    apply HasDerivAt.fun_sum
    intro u _
    apply HasDerivAt.fun_sum
    intro v _
    apply HasDerivAt.const_mul
    simpa only [hC] using wickHistory_hasDerivAt_markedOccurrence d h (C g u v) (C dg u v) o
  simp_rw [hsum, hE] at hdiff
  exact hdiff.unique (wickHistory_hasDerivAt_markedOccurrence d h (E g) (E dg) o)

/-- The endpoint average specialized to the actual centered sine
pairings. The same displacement acts on the ordinary and varied
entries whichever occurrence is distinguished. -/
theorem wickHistoryMarkedOccurrence_sum_sine {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (a b : Fin q → Option (Fin 2)) (x y : Fin q → JetLeg × Pt)
    (g dg : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :
    let C (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (u v : Fin q → Bool) :
        Matrix (Fin q) (Fin q) ℂ := fun i j =>
      G ((x i).1, sineWickSite (a i) (x i).2 (u i))
        ((y j).1, sineWickSite (b j) (y j).2 (v j))
    let E (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :
        Matrix (Fin q) (Fin q) ℂ := fun i j =>
      sineWickCovariance G (a i) (b j) (x i) (y j)
    (∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
      ((∏ i, (sineWickWeight (a i) (u i) : ℂ)) * (∏ j, (sineWickWeight (b j) (v j) : ℂ))) *
        wickHistoryMarkedOccurrence d h (C g u v) (C dg u v) o) =
      wickHistoryMarkedOccurrence d h (E g) (E dg) o :=
  wickHistoryMarkedOccurrence_sum_endpoints d h o
    (fun i u => (sineWickWeight (a i) u : ℂ)) (fun j v => (sineWickWeight (b j) v : ℂ))
    (fun i j u v => g ((x i).1, sineWickSite (a i) (x i).2 u)
      ((y j).1, sineWickSite (b j) (y j).2 v))
    (fun i j u v => dg ((x i).1, sineWickSite (a i) (x i).2 u)
      ((y j).1, sineWickSite (b j) (y j).2 v))

end TiltedIsing.Impl.RG.Packet3
