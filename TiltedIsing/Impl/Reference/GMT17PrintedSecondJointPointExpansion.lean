-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJointPrintedChildren
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedAnchorTerms
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondJointChildInduction
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import Mathlib.Tactic

/-! # Expanding the joint parent in indexed point words -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Finite signed word families can retain their original indices,
including multiplicities of coincident words, under the joint placement
sum. The bound is applied to each full phased parent. -/
theorem secondParentJointChildTest_hasSum_of_indexed_words {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (q : Probe 2 (2 * (d + 1)))
    {I : Fin (s + 1) → Type} [∀ i, Fintype (I i)]
    (u : ∀ i, I i → SecondChildPointWord (degree i)) (weight : ∀ i, I i → ℂ) :
    HasSum (fun x : Fin s → Position => ∑ t : ∀ i, I i, (∏ i, weight i (t i)) *
      secondParentPointTupleTest z q (fun i => u i (t i)) (Fin.cases 0 x))
      (secondParentJointChildTest z q (fun i => ∑ j, Finsupp.single (u i j) (weight i j))) := by
  classical
  let J := secondParentJointChildTest (degree := degree) z q
  let m (i : Fin (s + 1)) (j : I i) : SecondChildPointWords (degree i) :=
    Finsupp.single (u i j) (weight i j)
  change HasSum _ (J (fun i => ∑ j, m i j))
  rw [J.map_sum]
  have h (t : ∀ i, I i) : HasSum (fun x : Fin s → Position =>
      (∏ i, weight i (t i)) * secondParentPointTupleTest z q (fun i => u i (t i)) (Fin.cases 0 x))
      (J (fun i => m i (t i))) := by
    have hm (i : Fin (s + 1)) : m i (t i) =
        weight i (t i) • Finsupp.single (u i (t i)) (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [hm, J.map_smul_univ, smul_eq_mul]
    rw [secondParentJointChildTest_single]
    exact (secondParentPointTupleTest_summable z hD hZ q _).hasSum.mul_left _
  exact hasSum_sum (s := Finset.univ) (fun t _ => h t)

/-- For each inherited fast term the ordered resolution at the printed
anchor is exactly the prepared source term with its translation phase.
The top test keeps the rooted placement coefficient and the signed
quadratic or quartic projection coefficient. -/
theorem secondResolvedInheritedPoint_single_eq_printed (a w z : ℝ) (m : ℕ)
    (t : SecondInheritedRemainderIndex m) :
    let U := t.1
    let word := (topContourPlacementDatum U.1.2 U.2).1.val
    let e := U.2.1
    let δ := Fin.cases 0 U.2.2.2 (e 0).1 + (U.1.2 (e 0).1).sites (e 0).2
    let W := translateResolvedWord word δ
    let source : SecondCompleteChildIndex m := .inr (.inl t)
    Finsupp.single (secondRemainderTermWord m W t.2)
        (rescaleEven z m * (topPlacedCoefficient a U * (∏ i, fermiPhase (word i).2 δ)) *
          secondRemainderTermWeight m W t.2) =
      Finsupp.single (secondCompletePrintedChildWord m source)
        (secondCompletePrintedChildCoefficient a w z m source) := by
  intro U word e δ W source
  have he : secondCompletePrintedChildOffset m source = δ := rfl
  have hw : secondCompleteChildWord m source = secondRemainderTermWord m word t.2 := rfl
  have hc : secondCompleteChildCoefficient a w z m source =
      rescaleEven z m * (topPlacedCoefficient a U * secondRemainderTermWeight m word t.2) := rfl
  rw [secondCompletePrintedChildWord, he, hw, ← secondRemainderTermWord_translate]
  congr 1
  rw [secondCompletePrintedChildCoefficient, he, hw, hc, secondRemainderTerm_translationPhase]
  change _ * secondRemainderTermWeight m (translateResolvedWord word δ) t.2 = _
  rw [secondRemainderTermWeight_translate]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
