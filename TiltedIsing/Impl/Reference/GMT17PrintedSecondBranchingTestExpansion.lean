-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRegrouping
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedRelative
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import Mathlib.Tactic

/-! # The signed finite test at a printed branching placement -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem torusPairing_sum_of_continuous {ι : Type*} [Fintype ι] {d : ℕ}
    (q : Probe 2 (2 * (d + 1))) (F : ι → (Fin (2 * (d + 1)) → Momentum) → ℂ)
    (hF : ∀ i, Continuous (F i)) :
    torusPairing q (fun k => ∑ i, F i k) = ∑ i, torusPairing q (F i) := by
  classical
  let f (i : ι) (p : FreeMomenta (2 * d + 1)) :=
    F i (torusConservingMomenta q.color p) * ∏ j, (q.packet j).density (torusConservingMomenta q.color p j)
  have hf (i : ι) : MeasureTheory.Integrable (f i) := integrable_torusTest_of_continuous q (hF i)
  let B : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ (2 * (2 * d + 1)))⁻¹
  change B * (∫ p : FreeMomenta (2 * d + 1), _) = ∑ i, B * ∫ p, f i p
  rw [← Finset.mul_sum, ← MeasureTheory.integral_finsetSum _ (fun i _ => hf i)]
  apply congrArg (B * ·)
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with p
  exact Finset.sum_mul _ _ _

/-- At a fixed parent placement the conserving probe turns the signed
fast contraction in (6.58) into the sum of the tested finite tuple
responses. The exponential factorial remains outside the ordered
external embeddings. -/
theorem contractFastChildren_torusPairing_eq_ordered {s d : ℕ}
    (z : ℝ) (P : Fin (s + 1) → TreeWords) (q : Probe 2 (2 * (d + 1))) :
    let M (t : ∀ i, Fin (P i).length) := fun i => (P i).get (t i)
    let degree (t : ∀ i, Fin (P i).length) := fun i => (M t i).1
    let field (t : ∀ i, Fin (P i).length) (b : PlaneSlot (degree t)) := (M t b.1).2.field b.2
    torusPairing q ((contractFastChildren 1 z P).symbol d q.color) =
      ((s + 1).factorial : ℂ)⁻¹ * ∑ t : ∀ i, Fin (P i).length,
        (∏ i, (M t i).2.weight) *
        ∑ e, torusPairing q (parentOrderedSymbol (dressedLine 1 z) (field t) e q.color) := by
  classical
  intro M degree field
  let I := ∀ i, Fin (P i).length
  let B : ℂ := ((s + 1).factorial : ℂ)⁻¹
  let weight (t : I) := ∏ i, (M t i).2.weight
  let F (t : I) (e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree t)) :=
    parentOrderedSymbol (dressedLine 1 z) (field t) e q.color
  let G (t : I) (k : Fin (2 * (d + 1)) → Momentum) := B * weight t * ∑ e, F t e k
  have hF (t : I) (e) : Continuous (F t e) := continuous_parentOrderedSymbol _ _ _ _
  have hG (t : I) : Continuous (G t) :=
    continuous_const.mul (continuous_finsetSum _ fun e _ => hF t e)
  have hsymbol : (contractFastChildren 1 z P).symbol d q.color = fun k => ∑ t : I, G t k :=
    funext fun k => contractFastChildren_symbol_ordered 1 z P d q.color k
  rw [hsymbol]
  change torusPairing q (fun k => ∑ t : I, G t k) =
    B * ∑ t : I, weight t * ∑ e, torusPairing q (F t e)
  calc
    _ = ∑ t : I, torusPairing q (G t) := torusPairing_sum_of_continuous q G hG
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      calc
        _ = (B * weight t) * torusPairing q (fun k => ∑ e, F t e k) :=
          torusPairing_const_mul q (B * weight t) (fun k => ∑ e, F t e k)
        _ = (B * weight t) * ∑ e, torusPairing q (F t e) :=
          congrArg ((B * weight t) * ·) (torusPairing_sum_of_continuous q (F t) (hF t))
        _ = _ := mul_assoc _ _ _

/-- In a fixed branching response, the signed sum of one inherited
printed child's translations can be evaluated using the ordered
retained slots of its top tree. The formula keeps the top carry and
the ordered top fast contribution in their original field units. -/
theorem topChild_parentPreparedTranslation_hasSum_resolved {n s d : ℕ} {degree : Fin (n + 2) → ℕ}
    (a w z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (r : Fin (n + 2)) (v : PlaneSlot degree → Leg) (q : Probe 2 (2 * (d + 1)))
    (endpoints : Fin (s + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s, endpoints⟩) :
    let m := degree r
    let F := secondParentPointChildTest z r v q
    let P (x : Position) := ShellTree.words a 0 (fun _ => (w, 0)) ⟨s, endpoints⟩ x p
    let carry := if s = 0 then (endpoints 0).words a 0 else []
    let t := topPlacementEquiv endpoints p
    HasSum (fun x : Position =>
        TreeWords.response ((P x).flatMap (prepareWord z)) m (secondChildTranslationMultilinear m F 0))
      (rescaleEven z m * (TreeWords.response carry m (secondTranslatedRemainderMultilinear m F) +
        ∑ e : Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (endpoints i).degree),
          ∑ c : PlaneSlot (fun i => (endpoints i).degree) → Fin 4,
            let U : TopCanonicalPlacement m := ⟨⟨s, endpoints⟩, e, c, t⟩
            let word := (topContourPlacementDatum endpoints U.2).1.val
            let δ := Fin.cases 0 t (e 0).1 + (endpoints (e 0).1).sites (e 0).2
            topPlacedCoefficient a U * (∏ i, fermiPhase (word i).2 δ) *
              secondTranslatedRemainderResponse m F (translateResolvedWord word δ))) := by
  intro m F P carry t
  have h := topChild_parentPreparedTranslation_hasSum a w z hD hZ r v q endpoints p
  have hc : P 0 = carry ++ topFastChildWords a endpoints p :=
    topChild_words_eq_carry_append_fast a w endpoints p
  change HasSum _ (rescaleEven z m * (P 0).response m (secondTranslatedRemainderMultilinear m F)) at h
  rw [hc, treeWords_response_append, topFastChild_parentTranslatedRemainder_response_eq a z hD hZ hz r v q endpoints p] at h
  exact h

end TiltedIsing.Impl.Reference.GMT17Printed
