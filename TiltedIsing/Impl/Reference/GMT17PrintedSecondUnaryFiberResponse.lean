-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedUnaryChildSources
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryFastResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryFastResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondJointPrintedChildren
import Mathlib.Tactic

/-! # Replacing a unary printed child under its fast response -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem prepareWords_unaryFast_response (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (P : TreeWords) (m d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) :
    TreeWords.response (P.flatMap (prepareWord z)) m (secondUnaryFastResponse z m c k) =
      rescaleEven z m * P.response m (secondUnaryFastResponse z m c k) := by
  classical
  let R := secondUnaryFastResponse z m c k
  induction P with
  | nil => simp [TreeWords.response]
  | cons M P ih =>
    have hcons : TreeWords.response (M :: P) m R =
        TreeWords.response [M] m R + TreeWords.response P m R :=
      treeWords_response_append m [M] P R
    rw [List.flatMap_cons, treeWords_response_append, ih]
    change (prepareWord z M).response m R + rescaleEven z m * TreeWords.response P m R =
      rescaleEven z m * TreeWords.response (M :: P) m R
    rw [hcons]
    simp only [mul_add]
    congr 1
    obtain ⟨l, M⟩ := M
    by_cases h : l = m
    · subst l
      have hprep : (prepareWord z ⟨m, M⟩).response m R =
          ((prepareWord z ⟨m, M⟩).map fun N =>
            N.2.weight * secondUnaryFastResponse z N.1 c k N.2.field).sum := by
        unfold TreeWords.response
        congr 1
        apply List.map_congr_left
        intro N hN
        have he := prepareWord_mem_degree hN
        obtain ⟨u, N⟩ := N
        change u = m at he
        subst u
        simp only [dite_true]; rfl
      rw [hprep, secondUnaryFast_response_prepare z hz]
      simp [TreeWords.response, R, mul_assoc]
    · rw [prepareWord_response_eq_zero_of_degree_ne z _ m h]
      simp [TreeWords.response, h]

/-- The finite ordered resolution of a unary child gives the same fast
response at each degree and in every probe momentum. -/
theorem secondPrintedUnaryChildPointCoefficients_fast_eq (a w z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) {s m d : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s, endpoints⟩)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let F (u : SecondChildPointWord m) :=
      secondUnaryFastResponse z m c k (fun i => planeFieldAt (u i))
    let A := secondPrintedChildPointCoefficients a w z m (.inr ⟨s, endpoints⟩) p
    let B := secondResolvedTopChildPointCoefficients a z m endpoints p
    (∑ u ∈ A.support, A u * F u) = ∑ u ∈ B.support, B u * F u := by
  classical
  intro F A B
  let R := secondUnaryFastResponse z m c k
  let L := secondChildPointTestLinear F
  let P := ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ 0 p
  let carry := if s = 0 then (endpoints 0).words a 0 else []
  change L (secondTreeWordsPointCoefficients m (P.flatMap (prepareWord z))) = L B
  have hP : P = carry ++ topFastChildWords a endpoints p :=
    topChild_words_eq_carry_append_fast a w endpoints p
  rw [secondTreeWordsPointCoefficients_response m _ F R (fun _ => rfl),
    prepareWords_unaryFast_response z hz, hP,
    treeWords_response_append, mul_add]
  simp only [B, secondResolvedTopChildPointCoefficients, L, map_add, map_sum]
  rw [secondTreeWordsPointCoefficients_response m _ F R (fun _ => rfl),
    prepareWords_unaryFast_response z hz]
  apply congrArg (rescaleEven z m * carry.response m R + ·)
  rw [secondUnaryFast_topChild_response_eq_endpointCoords a z hz]
  simp only [Finset.mul_sum, secondChildPointTestLinear_single]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro color _
  let t := topPlacementEquiv endpoints p
  let U : TopCanonicalPlacement m := ⟨⟨s, endpoints⟩, e, color, t⟩
  let u := (topContourPlacementDatum endpoints U.2).1.val
  let x := Fin.cases 0 t (e 0).1 + (endpoints (e 0).1).sites (e 0).2
  let v := translateResolvedWord u x
  let A := rescaleEven z m * (topPlacedCoefficient a U * ∏ i, fermiPhase (u i).2 x)
  have h₂ := secondUnary_fast_remainder_response z hz c k A v
  have hr := secondParentChildResponse_remainder (degree := fun _ : Fin 1 => m)
    (dressedLine 1 z) c k 0 (fun _ => 0) A v
  change TreeWords.response (remainderAt m A v) m R =
      A * ∑ j, secondRemainderTermWeight m v j * F (secondRemainderTermWord m v j) at hr
  rw [hr] at h₂
  rw [Finset.mul_sum] at h₂
  change rescaleEven z m * (topPlacedCoefficient a U * (∏ i, fermiPhase (u i).2 x) * F v) =
    ∑ j, (A * secondRemainderTermWeight m v j) * F (secondRemainderTermWord m v j)
  rw [show rescaleEven z m * (topPlacedCoefficient a U * (∏ i, fermiPhase (u i).2 x) * F v) =
    A * F v from (mul_assoc _ _ _).symm]
  simp only [mul_assoc]
  exact h₂.symm

end TiltedIsing.Impl.Reference.GMT17Printed
