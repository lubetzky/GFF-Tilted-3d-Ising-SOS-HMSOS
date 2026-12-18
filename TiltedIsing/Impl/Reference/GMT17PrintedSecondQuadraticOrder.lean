-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondQuadraticReplacement
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondResolvedOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedParentTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointFubini
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointTests
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import Mathlib.Tactic

/-! # The complete resolved order after quadratic preparation -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem secondMixedRelativeTest_tsum_const {n d : ℕ}
    (K : PlaneKernel) (hT : PlaneTranslationInvariant K) (z : ℝ)
    (q : Probe 2 (2 * (d + 1))) :
    (∑' A, secondMixedRelativeTest (fun _ : Fin (n + 1) => K) z q A) =
      ∑' i : RootedTopWord d × PlaneWickDatum (n + 1) d,
        torusPairing q (secondOrderedWickSymbol K z q.color ⟨n, i⟩) := by
  let E := secondParentRelativeEquiv n d
  let R (i : RootedTopWord d × PlaneWickDatum (n + 1) d) :=
    torusPairing q (secondOrderedWickSymbol K z q.color ⟨n, i⟩)
  have h (A : SecondParentRelativeDatum n d) :
      secondMixedRelativeTest (fun _ : Fin (n + 1) => K) z q A = R (E A) := by
    refine (secondMixedRelativeTest_eq_rooted (fun _ => K) (fun _ => hT) z q A).trans ?_
    apply congrArg (torusPairing q)
    funext k
    exact (secondOrderedWickSymbol_factor K z q.color k ⟨n, E A⟩).symm
  exact (tsum_congr h).trans (E.tsum_eq R)

private theorem secondOrderedWickSymbol_unary_eq_of_eq_positive_degree {d : ℕ}
    (K L : PlaneKernel) (h : ∀ m, m ≠ 0 → K m = L m) (z : ℝ)
    (q : Probe 2 (2 * (d + 1))) (i : RootedTopWord d × PlaneWickDatum 1 d) :
    secondOrderedWickSymbol K z q.color ⟨0, i⟩ =
      secondOrderedWickSymbol L z q.color ⟨0, i⟩ := by
  funext k
  by_cases hm : i.2.degree 0 = 0
  · have hlen := selection_fast_length i.2.external
    change (planeInternalSlots i.2).length + 2 * (d + 1) =
      2 * ∑ j : Fin 1, (i.2.degree j + 1) at hlen
    rw [Fin.sum_univ_one, hm, zero_add] at hlen
    have hnil : planeInternalSlots i.2 = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [secondOrderedWickSymbol, planeWickTerm, hnil, List.isEmpty_nil, ite_true, mul_zero]
  · rw [secondOrderedWickSymbol_factor K z q.color k ⟨0, i⟩,
      secondOrderedWickSymbol_factor L z q.color k ⟨0, i⟩]
    apply congrArg (fun v : ℂ => secondOrderedWickSymbol (fun _ _ => 1) z q.color ⟨0, i⟩ k * v)
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.eq_zero j, h _ hm]

/-- The signed resolved series has exactly the same tested order after
replacing its quadratic rows by the native point preparation. The unary
parent has no fast contribution from a quadratic child at positive
output degree. The branching case applies the joint quadratic replacement
with all other child degrees present. -/
theorem secondResolvedOrder_eq_quadraticPreparedOrder :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 → (z : ℂ) = planeRatio (secondIncomingPoint a) →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ),
        let R := secondCompleteProjectedKernel a w z
        let P : PlaneKernel := fun m v =>
          if m = 0 then planePrepared (secondIncomingPoint a) m v else R m v
        (∑' t : SecondCompleteRelativeIndex n d,
          torusPairing q (secondCompleteRelativeSymbol a w z t q.color)) =
          ∑' i : RootedTopWord d × PlaneWickDatum (n + 1) d,
            torusPairing q (secondOrderedWickSymbol P z q.color ⟨n, i⟩) := by
  obtain ⟨r₁, hr₁, H₁⟩ := secondResolvedOrder_eq_collectedOrder
  obtain ⟨r₂, hr₂, H₂⟩ := secondResolvedBranchingOrder_eq_quadraticPrepared
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro a w ha hw z hz hZ d hd q n R P
  have h₁ := H₁ a w (ha.trans (min_le_left _ _)) (hw.trans (min_le_left _ _)) z hz d hd q n
  refine h₁.trans ?_
  cases n with
  | zero =>
    apply tsum_congr
    intro i
    apply congrArg (torusPairing q)
    exact secondOrderedWickSymbol_unary_eq_of_eq_positive_degree R P
      (fun m hm => funext fun v => (ite_eq_right hm).symm) z q i
  | succ n =>
    have hT : PlaneTranslationInvariant R := secondCompleteProjectedKernel_translationInvariant a w z
    have hP : PlaneTranslationInvariant P := by
      have hN : PlaneTranslationInvariant (planePrepared (secondIncomingPoint a)) := by
        apply secondPlanePrepared_translationInvariant_of_translationInvariant
        intro m v t
        exact congrArg₂ (· + ·) (planeBare_top_translationInvariant a m v t)
          (planeFastContribution_top_translationInvariant a m v t)
      intro m v t
      by_cases hm : m = 0
      · simpa only [P, hm, ite_true] using hN m v t
      · simpa only [P, hm, ite_false] using hT m v t
    exact (secondMixedRelativeTest_tsum_const R hT z q).symm.trans
      ((H₂ a w (ha.trans (min_le_right _ _)) (hw.trans (min_le_right _ _)) z hz hZ d hd q n).trans
        (secondMixedRelativeTest_tsum_const P hP z q))

end TiltedIsing.Impl.Reference.GMT17Printed
